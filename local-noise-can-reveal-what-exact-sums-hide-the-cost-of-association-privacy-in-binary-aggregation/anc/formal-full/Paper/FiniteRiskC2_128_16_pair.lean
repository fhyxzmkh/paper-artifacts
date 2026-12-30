import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FinitePair16Channel

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

namespace Paper
open ScalarRisk

/-- A rational prior reconstructed from the frozen support solver. -/
def c2PriorWeights_128_16_pair (r : Fin 129) : ℕ :=
  match r.val with
  | 0 => 198859073298299
  | 27 => 359055692458909
  | 50 => 26975203337636
  | 52 => 415110030905156
  | 76 => 415110030905156
  | 78 => 26975203337636
  | 101 => 359055692458909
  | 128 => 198859073298299
  | _ => 0

private def refGain : ℚ := 6944012 / 18821861

private theorem checked_reference :
    (1041505193 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 128 (integerPrior c2PriorWeights_128_16_pair) refGain ∧
      ∀ r, ratScalarPosteriorRisk 128 (integerPrior c2PriorWeights_128_16_pair) refGain r ≤ 1041510290 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 25765873) (b := 11877849) (s := 10^11)
    (al := 1041505196) (bl := 1041510287) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_128_16_pair ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

/-- The gap uses the exact fractional-threshold root at ε=4 and both original Walsh
moment equalities. The infeasibility statement about the exact CSV decimal is separate. -/
theorem c2Risk_128_16_pair :
    FrontierRiskBounds 128 pairGain16 (integerPrior c2PriorWeights_128_16_pair) 0.01041505192 0.01041510496 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_128_16_pair)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 1041505193 / 10^11) (b := 1041510290 / 10^11)
    (δ := 2 / 10^12) (e := 513 / 500000000000) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · obtain ⟨h₀,h₁⟩ := pairGain16_bounds
    exact ⟨(by norm_num [FinitePair16.gainLo] : (0 : ℝ) ≤ FinitePair16.gainLo).trans h₀,
      h₁.trans (by norm_num [FinitePair16.gainHi])⟩
  · norm_num [refGain, Set.mem_Icc]
  · obtain ⟨h₀,h₁⟩ := pairGain16_bounds
    rw [abs_sub_le_iff]
    norm_num [refGain]
    norm_num only [FinitePair16.gainLo, FinitePair16.gainHi] at h₀ h₁
    constructor <;> linarith only [h₀,h₁]
  · norm_num
  · norm_num

end Paper

