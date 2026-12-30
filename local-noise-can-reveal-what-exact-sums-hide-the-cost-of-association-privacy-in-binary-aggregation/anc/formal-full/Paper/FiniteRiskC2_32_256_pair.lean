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

theorem finiteChannel_256_pair :
    FiniteFrontierCertificate 256 2 (actualGain : ℝ) := by
  simpa only [actualGain, Rat.cast_div, Rat.cast_ofNat] using frontierCertificate_256_2

/-- Finite prior with the archived solver's original nonzero support. -/
def c2PriorWeights_32_256_pair (r : Fin 33) : ℕ := if r.val = 0 then 1000000000000000 else if r.val = 32 then 1000000000000000 else 0

private def refGain : ℚ := 1078937 / 11409242

private theorem checked_reference :
    (19269694626 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 32
      (integerPrior c2PriorWeights_32_256_pair) refGain ∧
      ∀ r, ratScalarPosteriorRisk 32 (integerPrior c2PriorWeights_32_256_pair) refGain r ≤ 19269694633 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 12488179) (b := 10330305) (s := 10^11)
    (al := 19269694629) (bl := 19269694630) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_32_256_pair ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem c2Risk_32_256_pair :
    FrontierRiskBounds 32 ((actualGain : ℝ)) (integerPrior c2PriorWeights_32_256_pair) 0.19269694526 0.19269694883 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_32_256_pair)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 19269694626 / 10^11) (b := 19269694633 / 10^11)
    (δ := 2 / 10^12) (e := 1 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [actualGain, Set.mem_Icc]
  · norm_num [refGain, Set.mem_Icc]
  · norm_num [actualGain, refGain, abs_sub_le_iff]
  · norm_num
  · norm_num

end Paper
