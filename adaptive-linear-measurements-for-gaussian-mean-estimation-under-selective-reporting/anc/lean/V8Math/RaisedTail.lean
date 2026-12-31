import V8Math.GaussianParts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem tailSlope_second :
    (∫ x, tailSlope x ^ 2 ∂standardG) = 2/(π*√3) := by
  have hg (x : ℝ) : phi x * tailSlope x ^ 2 =
      (√(2*π))⁻¹ * (2/π) * Real.exp (-(3/2)*x^2) := by
    rw [tailSlope_eq,phi_eq,mul_pow,show capBiasUnit^2 = 2/π from Real.sq_sqrt (by positivity),
      sq (Real.exp _),← Real.exp_add]
    rw [mul_mul_mul_comm,← Real.exp_add,show -x^2/2 + (-x^2/2 + -x^2/2) = -(3/2)*x^2 by ring]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  change (∫ x, phi x * tailSlope x ^ 2) = _
  simp_rw [hg]
  rw [integral_const_mul,integral_gaussian,show π/(3/2) = 2*π/3 by ring,
    Real.sqrt_div (by positivity)]
  field_simp

theorem raisedTail_identity :
    (∫ x, raisedTail x ^ 2 ∂standardG) =
      (∫ x, oddGaussianTail x ^ 2 ∂standardG) + ∫ x, tailSlope x ^ 2 ∂standardG := by
  let f := fun x => x * oddGaussianTail x ^ 2
  let g := fun x => oddGaussianTail x ^ 2 + tailSlope x ^ 2 - raisedTail x ^ 2
  have hf : Integrable f standardG := by
    refine (standardG_memLp.integrable (by norm_num)).mul_bdd
      (oddGaussianTail_meas.pow_const (2:ℕ)).aestronglyMeasurable (c := 1) ?_
    exact ae_of_all _ fun x => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (oddGaussianTail_bound _)
  have hi : Integrable (fun x => oddGaussianTail x ^ 2 + tailSlope x ^ 2) standardG :=
    oddGaussianTail_lp.integrable_sq.add tailSlope_lp.integrable_sq
  have hg : Integrable g standardG := hi.sub raisedTail_lp.integrable_sq
  have hd (x : ℝ) : HasDerivAt f (x*f x+g x) x := by
    have h : HasDerivAt oddGaussianTail (tailSlope x) x := dOddGaussianTail x
    unfold f g raisedTail
    convert (hasDerivAt_id' x).mul (h.pow 2) using 1
    norm_num
    ring
  have h := gaussian_integrate_parts hf hg hd
  unfold g at h
  rw [integral_sub hi raisedTail_lp.integrable_sq,
    integral_add oddGaussianTail_lp.integrable_sq tailSlope_lp.integrable_sq] at h
  exact (sub_eq_zero.mp h).symm

theorem raisedTail_quad :
    (∫ x, quadHermite x * raisedTail x ∂standardG) = 2*halfUnit := by
  let f := fun x => quadHermite x * oddGaussianTail x
  let g := fun x => 2*(x*oddGaussianTail x) - quadHermite x * raisedTail x
  have hf : Integrable f standardG := quadHermite_lp.integrable_mul oddGaussianTail_lp
  have h1 : Integrable (fun x => x*oddGaussianTail x) standardG :=
    standardG_memLp.integrable_mul oddGaussianTail_lp
  have h2 : Integrable (fun x => quadHermite x * raisedTail x) standardG :=
    quadHermite_lp.integrable_mul raisedTail_lp
  have hg : Integrable g standardG := (h1.const_mul 2).sub h2
  have hd (x : ℝ) : HasDerivAt f (x*f x+g x) x := by
    have h : HasDerivAt oddGaussianTail (tailSlope x) x := dOddGaussianTail x
    unfold f g raisedTail quadHermite
    convert (((hasDerivAt_id' x).pow 2).sub_const 1).mul h using 1
    norm_num
    ring
  have h := gaussian_integrate_parts hf hg hd
  unfold g at h
  rw [integral_sub (h1.const_mul _) h2,integral_const_mul,oddGaussianTail_first,mul_comm halfNoise] at h
  exact (sub_eq_zero.mp h).symm

end
end V8.RealModel
