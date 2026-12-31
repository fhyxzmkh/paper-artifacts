import V8Math.ThreeWidth
import V8Math.SpareMoment

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def crossingNumber (t x : ℝ) (p : ℝ × ℝ) := boundaryCount (threeTotal t p) x

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem crossingNumber_eq (t x : ℝ) :
    crossingNumber t x =
      ((threeTotal t) ⁻¹' uIcc (1-x) 1).indicator (fun _ => 1) +
      ((threeTotal t) ⁻¹' uIcc (-1-x) (-1)).indicator (fun _ => 1) := by
  funext p
  have he (s : Set ℝ) :
      s.indicator (fun _ => (1:ℝ)) (threeTotal t p) =
        (threeTotal t ⁻¹' s).indicator (fun _ => (1:ℝ)) p := by
    by_cases h : threeTotal t p ∈ s
    · rw [indicator_of_mem h,indicator_of_mem (show p ∈ threeTotal t ⁻¹' s from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ threeTotal t ⁻¹' s from h)]
  exact congrArg₂ (·+·) (he _) (he _)

theorem crossingNumber_int (t x : ℝ) :
    Integrable (crossingNumber t x) (P.prod Q) := by
  rw [crossingNumber_eq]
  exact ((integrable_const _).indicator ((threeTotal_meas t) measurableSet_uIcc)).add
    ((integrable_const _).indicator ((threeTotal_meas t) measurableSet_uIcc))

theorem crossingNumber_mean (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG (1.01^2)) (t x : ℝ) :
    (∫ p, crossingNumber t x p ∂P.prod Q) ≤ 2*0.238*|x| := by
  have hm (b : ℝ) := (threeTotal_meas t) (measurableSet_uIcc (a := b-x) (b := b))
  have he (b : ℝ) : (P.prod Q).real (threeTotal t ⁻¹' uIcc (b-x) b) ≤ 0.238*|x| := by
    simpa only [sub_right_comm b x b,sub_self,zero_sub,abs_neg] using
      threeTotal_width hp hq t (b-x) b
  rw [crossingNumber_eq]
  simp only [Pi.add_apply]
  rw [integral_add ((integrable_const _).indicator (hm 1))
      ((integrable_const _).indicator (hm (-1))),integral_indicator (hm 1),
    integral_indicator (hm (-1)),setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one]
  linarith only [he 1,he (-1)]

omit [IsProbabilityMeasure P] in
theorem ceiling_abs_mean {c : ℝ} (hp : DensityCeiling P standardG c) :
    (∫ x, |x| ∂P) ≤ c*capBiasUnit := by
  rw [← standardG_abs]
  exact hp.integral std_fourLp.integrable.abs abs_nonneg

theorem threeTotal_lp (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG (1.01^2)) (t : ℝ) :
    MemLp (threeTotal t) 2 (P.prod Q) := by
  have h1 : MemLp (fun p : ℝ × ℝ => p.1) 2 (P.prod Q) :=
    (hp.lp standardG_memLp).comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun p : ℝ × ℝ => p.2) 2 (P.prod Q) :=
    (hq.lp standardG_memLp).comp_measurePreserving measurePreserving_snd
  exact (h1.add (h2.const_mul _)).sub (memLp_const _)

theorem threeTotal_abs_mean (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG (1.01^2)) {t : ℝ} (ht : |t| ≤ 0.021) :
    (∫ p, |threeTotal t p| ∂P.prod Q) ≤ 2.1 := by
  have h1 : Integrable (fun p : ℝ × ℝ => |p.1|) (P.prod Q) :=
    measurePreserving_fst.integrable_comp_of_integrable (hp.int std_fourLp.integrable.abs)
  have h2 : Integrable (fun p : ℝ × ℝ => |p.2|) (P.prod Q) :=
    measurePreserving_snd.integrable_comp_of_integrable (hq.int std_fourLp.integrable.abs)
  have hi : Integrable (fun p : ℝ × ℝ => |p.1|+√2*|p.2|) (P.prod Q) := h1.add (h2.const_mul _)
  have hj : Integrable (fun p : ℝ × ℝ => |p.1|+√2*|p.2|+4*|t|) (P.prod Q) :=
    hi.add (integrable_const _)
  have he (p : ℝ × ℝ) : |threeTotal t p| ≤ |p.1|+√2*|p.2|+4*|t| := by
    apply (abs_sub _ _).trans
    rw [abs_mul (4:ℝ),abs_of_pos (by norm_num : (0:ℝ)<4)]
    apply add_le_add _ le_rfl
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<√2)]
  refine (integral_mono ((threeTotal_lp hp hq t).integrable (by norm_num)).abs hj he).trans ?_
  rw [integral_add hi (integrable_const _),integral_add h1 (h2.const_mul _),integral_const_mul,
    integral_fun_fst (fun x : ℝ => |x|),integral_fun_snd (fun x : ℝ => |x|),integral_const]
  simp only [probReal_univ,one_smul]
  have hs : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb : capBiasUnit ≤ 0.798 := by nlinarith [biasUnit_bounds.2.1]
  have h3 := mul_le_mul hs (ceiling_abs_mean hq) (integral_nonneg (fun _ => abs_nonneg _))
    (by norm_num)
  linarith only [ceiling_abs_mean hp,h3,ht,hb]

end
end V8.RealModel
