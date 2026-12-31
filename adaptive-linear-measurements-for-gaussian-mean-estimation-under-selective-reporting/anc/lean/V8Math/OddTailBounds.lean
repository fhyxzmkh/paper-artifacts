import V8Math.ScoreTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem oddGaussianTail_zero : oddGaussianTail 0 = 0 := by simp [oddGaussianTail]
theorem oddGaussianTail_odd (x : ℝ) : oddGaussianTail (-x) = -oddGaussianTail x := by
  simp [oddGaussianTail]

theorem oddGaussianTail_deriv (x : ℝ) :
    HasDerivAt oddGaussianTail (capBiasUnit * Real.exp (-x^2/2)) x := by
  have h : HasDerivAt (fun y : ℝ => Q (-y)) (-phi (-x) * (-1)) x :=
    (dQ (-x)).comp x (hasDerivAt_id' x).neg
  have he : -phi (-x) * (-1) - -phi x = capBiasUnit * Real.exp (-x^2/2) := by
    rw [← capBiasUnit_density,phi_eq,phi_eq,phi_eq,neg_sq]
    norm_num
    ring
  rw [← he]
  exact h.sub (dQ x)

theorem oddGaussianTail_bounds {u : ℝ} (hu : 0 ≤ u) :
    capBiasUnit*u*(1-u^2/6) ≤ oddGaussianTail u ∧ oddGaussianTail u ≤ capBiasUnit*u := by
  have hb := biasUnit_pos
  have hlow (x : ℝ) : HasDerivAt (fun y => oddGaussianTail y - capBiasUnit*y*(1-y^2/6))
      (capBiasUnit * (Real.exp (-x^2/2) - (1-x^2/2))) x := by
    have he := (oddGaussianTail_deriv x).sub (((hasDerivAt_id' x).const_mul capBiasUnit).mul
      ((((hasDerivAt_id' x).pow 2).div_const 6).const_sub 1))
    convert he using 1
    simp only [Pi.pow_apply]
    ring
  have hupp (x : ℝ) : HasDerivAt (fun y => capBiasUnit*y - oddGaussianTail y)
      (capBiasUnit - capBiasUnit*Real.exp (-x^2/2)) x := by
    convert ((hasDerivAt_id' x).const_mul capBiasUnit).sub (oddGaussianTail_deriv x) using 1
    ring
  have ml := monotone_of_deriv_nonneg (fun x => (hlow x).differentiableAt) (fun x => by
    rw [(hlow x).deriv]
    exact mul_nonneg hb.le (sub_nonneg.mpr (by linarith [Real.add_one_le_exp (-x^2/2)])))
  have mh := monotone_of_deriv_nonneg (fun x => (hupp x).differentiableAt) (fun x => by
    rw [(hupp x).deriv]
    exact sub_nonneg.mpr (mul_le_of_le_one_right hb.le
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))))
  constructor
  · simpa only [oddGaussianTail_zero,mul_zero,zero_mul,sub_zero,sub_nonneg] using ml hu
  · simpa only [oddGaussianTail_zero,mul_zero,zero_mul,sub_zero,sub_nonneg] using mh hu

theorem normal_avoid (x : ℝ) : ∀ᵐ y ∂standardG, y ≠ x := by
  have hac : standardG ≪ volume := gaussianReal_absolutelyContinuous _ (by norm_num)
  apply hac.ae_le
  change ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x
  rw [ae_iff]
  simp

theorem signStep_sq {y : ℝ} (h : y ≠ 0) : signStep y ^ 2 = 1 := by
  rcases lt_or_gt_of_ne h with hl|hg
  · norm_num [signStep,hl,not_lt.mpr hl.le]
  · norm_num [signStep,hg]

theorem normal_sign_square (u : ℝ) :
    (∫ z, signStep (u+z)^2 ∂standardG) = 1 := by
  have he : (fun z => signStep (u+z)^2) =ᵐ[standardG] (fun _ => 1) := by
    filter_upwards [normal_avoid (-u)] with y hy
    exact signStep_sq (by intro h; apply hy; linarith)
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

end
end V8.RealModel
