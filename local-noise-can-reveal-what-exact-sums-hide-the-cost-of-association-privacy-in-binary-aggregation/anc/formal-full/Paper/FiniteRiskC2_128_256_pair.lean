import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FiniteFrontierRows256

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Paper
open ScalarRisk

private def actualGain : ℚ := 3782677236577227 / 40000000000000000

/-- Finite prior with the archived solver's original nonzero support. -/
def c2PriorWeights_128_256_pair (r : Fin 129) : ℕ := if r.val = 0 then 982137057317708 else if r.val = 64 then 35725885364584 else if r.val = 128 then 982137057317708 else 0

private def refGain : ℚ := 1078937 / 11409242

private theorem checked_reference :
    (10121276556 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 128
      (integerPrior c2PriorWeights_128_256_pair) refGain ∧
      ∀ r, ratScalarPosteriorRisk 128 (integerPrior c2PriorWeights_128_256_pair) refGain r ≤ 10121276571 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 12488179) (b := 10330305) (s := 10^11)
    (al := 10121276559) (bl := 10121276568) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_128_256_pair ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem c2Risk_128_256_pair :
    FrontierRiskBounds 128 ((actualGain : ℝ)) (integerPrior c2PriorWeights_128_256_pair) 0.10121276456 0.10121277071 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_128_256_pair)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 10121276556 / 10^11) (b := 10121276571 / 10^11)
    (δ := 2 / 10^12) (e := 2 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [actualGain, Set.mem_Icc]
  · norm_num [refGain, Set.mem_Icc]
  · norm_num [actualGain, refGain, abs_sub_le_iff]
  · norm_num
  · norm_num

end Paper
