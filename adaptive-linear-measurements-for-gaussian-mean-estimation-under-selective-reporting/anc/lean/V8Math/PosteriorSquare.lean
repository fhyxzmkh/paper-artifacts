import V8Math.PosteriorDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {M t : ℝ}

def postFactor (M t : ℝ) := Real.exp (M^2/(1+t))/√(1-t^2)

theorem posterior_shrink (ht : 0 ≤ t) (hl : t < 1) :
    2*t/(1+t)<1 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem posterior_root (ht : 0 ≤ t) (hl : t < 1) :
    √(1-t^2)*√(1-2*t/(1+t)) = 1-t := by
  rw [← Real.sqrt_mul (by nlinarith)]
  have he : (1-t^2)*(1-2*t/(1+t)) = (1-t)^2 := by
    field_simp
    ring
  rw [he,Real.sqrt_sq (by linarith)]

theorem postRatio_sq (M : ℝ) (ht : 0 ≤ t) (hl : t < 1) (u : ℝ) :
    postRatio M t u ^ 2 =
      postFactor M t * postRatio (2*M/(1+t)) (2*t/(1+t)) u := by
  have hp : 0 < 1-t := by linarith
  have ha : (u^2/2-(u-M)^2/(2*(1-t)))+(u^2/2-(u-M)^2/(2*(1-t))) =
      M^2/(1+t) + (u^2/2-(u-2*M/(1+t))^2/(2*(1-2*t/(1+t)))) := by
    rw [show 1-2*t/(1+t) = (1-t)/(1+t) by field_simp;ring]
    field_simp
    ring
  rw [postRatio,postFactor,postRatio,mul_pow,inv_pow,Real.sq_sqrt hp.le,sq,
    ← Real.exp_add,ha,Real.exp_add,div_eq_mul_inv]
  rw [← posterior_root ht hl,mul_inv]
  ring

theorem postRatio_second (M : ℝ) (ht : 0 ≤ t) (hl : t < 1) :
    MemLp (postRatio M t) 2 standardG ∧
    (∫ u, postRatio M t u ^ 2 ∂standardG) = postFactor M t := by
  obtain ⟨hi,he⟩ := postRatio_mass (2*M/(1+t)) (posterior_shrink ht hl)
  rw [memLp_two_iff_integrable_sq (postRatio_meas _ _).aestronglyMeasurable]
  simp_rw [postRatio_sq M ht hl]
  exact ⟨hi.const_mul _,by rw [integral_const_mul,he,mul_one]⟩

theorem postRatio_chi (M : ℝ) (ht : 0 ≤ t) (hl : t < 1) :
    (∫ u, (postRatio M t u-1)^2 ∂standardG) = postFactor M t-1 := by
  obtain ⟨hi,he⟩ := postRatio_mass M hl
  obtain ⟨hj,hj'⟩ := postRatio_second M ht hl
  simp_rw [sub_sq,mul_one,one_pow]
  rw [integral_add (f := fun u => postRatio M t u^2-2*postRatio M t u) (hj.integrable_sq.sub (hi.const_mul 2)) (integrable_const _),
    integral_sub hj.integrable_sq (hi.const_mul 2),integral_const_mul,he,hj',
    integral_const,probReal_univ,one_smul]
  ring

end
end V8.RealModel
