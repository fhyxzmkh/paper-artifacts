import V8Math.DensityCeiling
import V8Math.SwitchVariation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem normal_interval (a b : ℝ) : standardG.real (uIcc a b) ≤ phi 0*|a-b| := by
  have hi : (∫ z in uIcc a b, phi z) = standardG.real (uIcc a b) := by
    rw [← integral_indicator_one measurableSet_uIcc,
      integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0),
      ← integral_indicator measurableSet_uIcc]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ uIcc a b <;> simp [hx,phi]
  have hm : volume.real (uIcc a b) = |a-b| := by
    rcases le_total a b with h|h
    · rw [uIcc_of_le h,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [uIcc_of_ge h,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]
  have h0 : IntegrableOn phi (uIcc a b) volume := phi_cont.integrableOn_Icc
  have h1 : IntegrableOn (fun _ => phi 0) (uIcc a b) volume := continuous_const.integrableOn_Icc
  have h2 (x : ℝ) : phi x ≤ phi 0 := by
    rw [phi_eq,phi_eq 0]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [← hi,← hm,mul_comm,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on h0 h1 measurableSet_uIcc (fun x _ => h2 x)

def threeTotal (t : ℝ) (p : ℝ × ℝ) := p.1+√2*p.2-4*t

theorem threeTotal_meas (t : ℝ) : Measurable (threeTotal t) := by unfold threeTotal;fun_prop

theorem threeTotal_gaussian (t a b : ℝ) :
    planeG.real ((threeTotal t) ⁻¹' uIcc a b) ≤ (phi 0/√3)*|a-b| := by
  let u := 1/√3
  let v := √2/√3
  have h3 : 0 < √(3:ℝ) := by positivity
  have h : u^2+v^2=1 := by
    unfold u v
    rw [div_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have he : (threeTotal t) ⁻¹' uIcc a b =
      (planeMix u v) ⁻¹' uIcc ((a+4*t)/√3) ((b+4*t)/√3) := by
    ext p
    have heq : planeMix u v p = (threeTotal t p+4*t)/√3 := by
      unfold u v planeMix threeTotal
      ring
    simp only [mem_preimage,mem_uIcc,heq,div_le_div_iff_of_pos_right h3,add_le_add_iff_right]
  rw [he,(planeMix_preserving h).measureReal_preimage measurableSet_uIcc.nullMeasurableSet]
  refine (normal_interval _ _).trans ?_
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos h3]
  exact le_of_eq (by ring)

theorem threeTotal_density_numeric : 1.01^3*(phi 0/√3) < (0.238:ℝ) := by
  have h1 : phi 0 ≤ 0.399 := by
    have he : capBiasUnit ≤ 0.798 := by nlinarith [biasUnit_bounds.2.1]
    linarith only [he,capBiasUnit_density]
  have h2 : 1.732 ≤ √(3:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [h1,h2]

theorem threeTotal_width {P Q : Measure ℝ} (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG (1.01^2)) (t a b : ℝ) :
    (P.prod Q).real ((threeTotal t) ⁻¹' uIcc a b) ≤ 0.238*|a-b| := by
  have h := (hp.prod hq).event ((threeTotal t) ⁻¹' uIcc a b)
  apply (h.trans (mul_le_mul_of_nonneg_left (threeTotal_gaussian t a b) (by norm_num))).trans
  rw [← mul_assoc,show (1.01:ℝ)*1.01^2 = 1.01^3 by ring]
  exact mul_le_mul_of_nonneg_right threeTotal_density_numeric.le (abs_nonneg _)

end
end V8.RealModel
