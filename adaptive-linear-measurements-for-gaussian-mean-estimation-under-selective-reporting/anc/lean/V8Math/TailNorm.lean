import V8Math.TailDerivatives

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem twiceRaised_translate (a : ℝ) :
    MemLp (fun x => twiceRaised (x+a)) 2 standardG ∧
    gNorm (fun x => twiceRaised (x+a)) ≤
      √(2+4*a^2+a^4) + 2*capBiasUnit*√(1+a^2) + 0.49 := by
  let u := fun x => quadHermite (x+a) * oddGaussianTail (x+a)
  let v := fun x => 2*(x+a)*tailSlope (x+a)
  let w := fun x => tailCurvature (x+a)
  have ht := oddGaussianTail_meas
  have hd := tailSlope_meas
  have h0 := biasUnit_pos
  have mu : Measurable u := by unfold u quadHermite; fun_prop
  have mv : Measurable v := by unfold v; fun_prop
  have mw : Measurable w := by unfold w tailCurvature; fun_prop
  obtain ⟨hu,h1⟩ := gNorm_pointwise mu (translatedQuad_lp a) (fun x => by
    unfold u
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (oddGaussianTail_bound _))
  obtain ⟨hv,h2⟩ := gNorm_pointwise mv ((translatedId_lp a).const_mul (2*capBiasUnit)) (fun x => by
    unfold v
    rw [mul_right_comm,abs_mul,abs_mul (2*capBiasUnit),abs_of_nonneg
      (show 0 ≤ 2*tailSlope (x+a) from mul_nonneg (by norm_num) (tailSlope_nonneg _)),
      abs_of_nonneg (show 0 ≤ 2*capBiasUnit by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [tailSlope_bound (x+a)]) (abs_nonneg _))
  obtain ⟨hw,h3⟩ := gNorm_pointwise mw (memLp_const (0.49:ℝ)) (fun x => by
    rw [abs_of_pos (by norm_num : (0:ℝ)<0.49)]
    exact tailCurvature_bound _)
  rw [translatedQuad_norm] at h1
  rw [gNorm_mul,translatedId_norm,abs_of_pos (by positivity : 0 < 2*capBiasUnit)] at h2
  unfold gNorm at h3
  rw [integral_const,probReal_univ,one_smul,Real.sqrt_sq (by norm_num)] at h3
  refine ⟨(hu.sub hv).add hw,?_⟩
  exact (gNorm_add (hu.sub hv) hw).trans
    (add_le_add ((gNorm_sub hu hv).trans (add_le_add h1 h2)) h3)

theorem small_half_exp {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 0.01) :
    Real.exp (a^2/2) ≤ 1.0001 := by
  have h : a^2/2 ≤ 0.00005 := by nlinarith
  refine (Real.exp_le_exp.mpr h).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem twiceRaised_bound {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 0.01) :
    Real.exp (a^2/2) * (√(2+4*a^2+a^4) + 2*capBiasUnit*√(1+a^2) + 0.49) < 3.53 := by
  have h0 := biasUnit_pos
  have h1 : √(2+4*a^2+a^4) ≤ 1.415 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by linarith [pow_le_pow_left₀ ha hu 2,pow_le_pow_left₀ ha hu 4]⟩
  have h2 : √(1+a^2) ≤ 1.0001 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  have h3 : 2*capBiasUnit ≤ 1.6 := by nlinarith [biasUnit_bounds.2.1]
  have h4 := add_le_add h1 (mul_le_mul h3 h2 (Real.sqrt_nonneg _) (by norm_num))
  exact lt_of_le_of_lt (mul_le_mul (small_half_exp ha hu)
    (add_le_add h4 (le_refl (0.49:ℝ))) (by positivity) (by norm_num)) (by norm_num)

theorem tiltTail_second_bound {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 0.01) :
    MemLp (tiltTranslate a twiceRaised) 2 standardG ∧ gNorm (tiltTranslate a twiceRaised) ≤ 3.53 := by
  obtain ⟨hi,h⟩ := twiceRaised_translate a
  refine ⟨tiltTranslate_lp a twiceRaised_meas hi,?_⟩
  rw [tiltTranslate_norm a twiceRaised_meas]
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans (twiceRaised_bound ha hu).le

end
end V8.RealModel
