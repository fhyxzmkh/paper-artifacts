import Paper.SharpHighLower
import Paper.RateTestingScalar

set_option autoImplicit false

namespace Paper

open MeasureTheory

variable {n T : ℕ}

theorem localized_information_le_of_bounded_population_loss {a m U : ℝ}
    (ha : 0 < a) (hm : 0 ≤ m) (hma : m*a < 1) (d : Fin (n+1) → ℝ)
    (hBound : ∀ θ ∈ Set.Icc (-a) a,
      ∑ k, Score.observedMass n m θ k * (d k-θ)^2 ≤ U) :
    (n*m^2/(1-m^2*a^2)+Real.pi^2/a^2)⁻¹ ≤ U := by
  have hA : IntervalIntegrable (fun θ => Score.priorAmplitude a θ^2) volume (-a) a :=
    ((Score.continuous_priorAmplitude a).pow 2).intervalIntegrable _ _
  have hg : Continuous (fun θ => ∑ k, Score.observedMass n m θ k * (d k-θ)^2) := by
    apply continuous_finsetSum Finset.univ
    intro k _
    unfold Score.observedMass ScalarRisk.binomialCountMass
    fun_prop
  have hInt : IntervalIntegrable (fun θ => Score.priorAmplitude a θ^2 *
      (∑ k, Score.observedMass n m θ k * (d k-θ)^2)) volume (-a) a :=
    (((Score.continuous_priorAmplitude a).pow 2).mul hg).intervalIntegrable _ _
  refine (Score.localizedBayesRisk_lower n ha hm hma d).trans ?_
  rw [Score.localizedBayesRisk_eq_weighted]
  calc
    _ ≤ ∫ θ in -a..a, Score.priorAmplitude a θ^2 * U :=
      intervalIntegral.integral_mono_on (by linarith) hInt (hA.mul_const U)
        (fun θ hθ => mul_le_mul_of_nonneg_left (hBound θ hθ) (sq_nonneg _))
    _ = U := by
      rw [intervalIntegral.integral_mul_const, Score.integral_priorAmplitude_sq ha, one_mul]

theorem localized_coordinateRisk_lower (Q : Channel T) (t : Fin T)
    (hn : 0 < n) {μ : Fin T → ℝ} (hcal : Calibrated Q μ)
    {a ρ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hρ : 0 < ρ) (hma : μ t*a < 1) :
    ((n*(μ t)^2/(1-(μ t)^2*a^2)+Real.pi^2/a^2)⁻¹ - (1+ρ⁻¹)/(n : ℝ)) /
      (4*(1+ρ)) ≤ coordinateRisk n Q := by
  let _ : Nonempty (Fin T) := ⟨t⟩
  apply le_ciInf
  intro d
  let f (k : Fin (n+1)) := localizedSignClip a (2*d t k-1)
  let U := 4*(1+ρ)*worstLoss Q (coordinateAsJoint d)+(1+ρ⁻¹)/(n : ℝ)
  have hBound (θ : ℝ) (ht : θ ∈ Set.Icc (-a) a) :
      ∑ k, Score.observedMass n (μ t) θ k * (f k-θ)^2 ≤ U := by
    have hθ : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hg (k : Counts n T) : 0 ≤ tiltedRelease Q n t θ k :=
      pushMass_nonneg_of_nonneg counts _
        (fun y => Finset.prod_nonneg fun j _ => tiltedOutputMass_nonneg Q t hθ (y j)) k
    simp_rw [Score.observedMass_eq_countMass]
    rw [mul_comm (μ t) θ, ← tiltedRelease_target_count Q hcal t θ, sum_pushMass_expectation]
    refine (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
      (localizedSignClip_squared ht (2*d t (k t)-1)) (hg k))).trans ?_
    rw [tiltedRelease, sum_pushMass_expectation]
    exact reportTarget_loss_bound Q t hθ hρ hn (coordinateAsJoint d)
  have hInfo := localized_information_le_of_bounded_population_loss ha (hcal t).1.le hma f hBound
  refine (div_le_iff₀ (by positivity : 0 < 4*(1+ρ))).mpr ?_
  change _ ≤ worstLoss Q (coordinateAsJoint d) * (4*(1+ρ))
  rw [mul_comm (worstLoss Q (coordinateAsJoint d))]
  dsimp only [U] at hInfo
  linarith only [hInfo]

end Paper
