import CenteredMoment
open Matrix MeasureTheory ProbabilityTheory Finset Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)
open InnerProductSpace

lemma lin_variance (v : E) :
    expectG E (gvar (innerSL ℝ v)^2) = ‖v‖^2 := by
  have h := variance_dual_stdGaussian (innerSL ℝ v)
  rw [variance_eq_integral (by fun_prop),integral_strongDual_stdGaussian,
    innerSL_apply_norm] at h
  simp only [sub_zero] at h
  exact h

lemma lin_covariance (L : E →L[ℝ] ℝ) (v : E) :
    expectG E (gvar (innerSL ℝ v) * gvar L) = L v := by
  obtain ⟨w,rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective L
  have h := exp_plus_sq (expectG E) (gvar (innerSL ℝ v)) (gvar (innerSL ℝ w))
  have he : gvar (innerSL ℝ v) + gvar (innerSL ℝ w) = gvar (innerSL ℝ (v+w)) := by
    rw [map_add];rfl
  rw [he,lin_variance,lin_variance,lin_variance,norm_add_sq_real] at h
  change expectG E (gvar (innerSL ℝ v) * gvar (innerSL ℝ w)) = ⟪w,v⟫_ℝ
  rw [real_inner_comm]
  linarith

def retained (H : E →ₗ[ℝ] Mat) := mass (expectG E) (fun i j => gvar (entryG H i j))

omit [DecidableEq I] in
theorem cov_ceiling (H : E →ₗ[ℝ] Mat) {p z : ℝ}
    (op : ∀ x, ∑ i, ∑ j, (H x i j)^2 ≤ z*‖x‖^2) (hz : 0 ≤ z)
    (hm : retained H ≤ p) :
    covEnergy (expectG E) (fun i j => gvar (entryG H i j)) ≤ p*z := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hm hz)
  unfold covEnergy retained mass
  simp only [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ E).surjective (entryG H i a)
  have hh : innerSL ℝ v = entryG H i a := hv
  rw [← hh,← sq,lin_variance,mul_comm]
  simp_rw [lin_covariance]
  exact op v

/-- Obstruction for the retained Gaussian series after trimming.
No fourth or sixth moment estimates are parameters. -/
theorem trimmed_obstruction (H : E →ₗ[ℝ] Mat)
    (hl : marginal (fun x => H x * (H x)ᵀ)) (hr : marginal (fun x => (H x)ᵀ*H x))
    {p D m d z : ℝ} (hp : 0 < p) (dim : (Fintype.card I : ℝ)=p)
    (hz : 0 ≤ z) (op : ∀ x, ∑ i, ∑ j, (H x i j)^2 ≤ z*‖x‖^2)
    (hd : 0 ≤ d) (hm : m ≤ 1) (hD : D ≤ d*(d+2))
    (trim : m - 4*D ≤ retained H/p) (massCap : retained H ≤ p)
    {N : E → ℝ} (hi : Integrable N γ) (dom : ∀ x, deviation H x 1 ≤ N x)
    (bound : (∫ x, N x ∂γ) ≤ 6*p*D) :
    m ≤ 25/4 * quarter d + √z :=
  sharp_step hd hz hm hD trim (gram_moment_bound H hl hr hp dim hi dom bound)
    (actual_gram (entryG H) hp dim (cov_ceiling H op hz massCap))

end
end Polar

#print axioms Polar.lin_variance
#print axioms Polar.lin_covariance
#print axioms Polar.cov_ceiling
#print axioms Polar.trimmed_obstruction
