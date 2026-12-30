import Paper.BinomialScore
import Paper.ScoreFinite

open scoped BigOperators

set_option autoImplicit false

namespace Paper.Score

private theorem localized_abs_product_lt_one {μ θ a : ℝ} (hμ : 0 ≤ μ)
    (hBound : μ * a < 1) (hθ : θ ∈ Set.Icc (-a) a) : |μ * θ| < 1 := by
  rw [abs_mul, abs_of_nonneg hμ]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr hθ) hμ).trans_lt hBound

private theorem continuousOn_binomialScore (n : ℕ) {a μ : ℝ} (hμ : 0 ≤ μ)
    (hBound : μ * a < 1) (k : Fin (n + 1)) :
    ContinuousOn (fun θ => binomialScore n μ θ k) (Set.Icc (-a) a) := by
  let p (θ : ℝ) := (1 + μ * θ) / 2
  have hP : Continuous p := by dsimp [p]; fun_prop
  have hDen : Continuous (fun θ => 2 * p θ * (1 - p θ)) :=
    (continuous_const.mul hP).mul (continuous_const.sub hP)
  have hNum : Continuous (fun θ => (k.val : ℝ) - n * p θ) :=
    continuous_const.sub (continuous_const.mul hP)
  have hn (θ : ℝ) (hθ : θ ∈ Set.Icc (-a) a) : 2 * p θ * (1 - p θ) ≠ 0 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (localized_abs_product_lt_one hμ hBound hθ)
    have h0 : 0 < p θ := by dsimp [p]; linarith
    have h1 : 0 < 1 - p θ := by dsimp [p]; linarith
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) h0) h1)
  change ContinuousOn (fun θ => μ / (2 * p θ * (1 - p θ)) * ((k.val : ℝ) - n * p θ)) _
  exact (continuous_const.continuousOn.div hDen.continuousOn hn).mul hNum.continuousOn

private noncomputable def binomialLikelihood (n : ℕ) {a μ : ℝ} (hμ : 0 ≤ μ)
    (hBound : μ * a < 1) : FiniteLikelihood (Fin (n + 1)) a where
  mass := observedMass n μ
  score := binomialScore n μ
  mass_derivative _ hθ := observedMass_hasDerivAt (localized_abs_product_lt_one hμ hBound hθ)
  mass_nonneg _ hθ := observedMass_nonneg (localized_abs_product_lt_one hμ hBound hθ).le
  mass_sum θ _ := observedMass_sum n μ θ
  score_continuous := continuousOn_binomialScore n hμ hBound
  score_mean_zero θ _ := binomialScore_mean_zero n μ θ

private noncomputable def errorScoreMoment (n : ℕ) (a μ : ℝ) (d : Fin (n + 1) → ℝ) (θ : ℝ) : ℝ :=
  ∑ k, observedMass n μ θ k * (priorAmplitude a θ * (d k - θ)) *
    (2 * priorSlope a θ + priorAmplitude a θ * binomialScore n μ θ k)

/-- Integration by parts in the localized experiment gives unit expectation
of the estimation error times the joint score. -/
theorem localized_error_score_identity (n : ℕ) {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ)
    (hBound : μ * a < 1) (d : Fin (n + 1) → ℝ) :
    (∫ θ in -a..a, errorScoreMoment n a μ d θ) = 1 :=
  (binomialLikelihood n hμ hBound).error_score_identity ha d

noncomputable def localizedBayesRisk (n : ℕ) (a μ : ℝ) (d : Fin (n + 1) → ℝ) : ℝ :=
  ∫ θ in -a..a, ∑ k, observedMass n μ θ k * (priorAmplitude a θ * (d k - θ)) ^ 2

/-- The localized Bayes lower bound from the prior and binomial observation information. -/
theorem localizedBayesRisk_lower (n : ℕ) {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ)
    (hBound : μ * a < 1) (d : Fin (n + 1) → ℝ) :
    (n * μ ^ 2 / (1 - μ ^ 2 * a ^ 2) + Real.pi ^ 2 / a ^ 2)⁻¹ ≤
      localizedBayesRisk n a μ d := by
  have hDen : 0 < 1 - μ ^ 2 * a ^ 2 := by
    rw [← mul_pow]
    nlinarith [mul_nonneg hμ ha.le]
  exact (binomialLikelihood n hμ hBound).bayesRisk_lower ha _ (by positivity)
    (fun θ hθ => binomialInformation_le n hμ (abs_le.mpr hθ) hBound) d

theorem localizedBayesRisk_eq_weighted (n : ℕ) (a μ : ℝ) (d : Fin (n + 1) → ℝ) :
    localizedBayesRisk n a μ d =
      ∫ θ in -a..a, priorAmplitude a θ ^ 2 * (∑ k, observedMass n μ θ k * (d k - θ)^2) := by
  unfold localizedBayesRisk
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Paper.Score
