import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FiniteFrontierRows16

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Paper
open ScalarRisk


private def actualGain : ℚ := 5138150559735867 / 20000000000000000

theorem finiteChannel_16_triple :
    FiniteFrontierCertificate 16 3 (actualGain : ℝ) := by
  simpa only [actualGain, Rat.cast_div, Rat.cast_ofNat] using frontierCertificate_16_3

/-- Finite prior with the archived solver's original nonzero support. -/
def c2PriorWeights_32_16_triple (r : Fin 33) : ℕ := if r.val = 0 then 701405423001912 else if r.val = 16 then 597189153996178 else if r.val = 32 then 701405423001912 else 0

private def refGain : ℚ := 2415795 / 9403364

private theorem checked_reference :
    (6231738045 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 32
      (integerPrior c2PriorWeights_32_16_triple) refGain ∧
      ∀ r, ratScalarPosteriorRisk 32 (integerPrior c2PriorWeights_32_16_triple) refGain r ≤ 6231738154 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 11819159) (b := 6987569) (s := 10^11)
    (al := 6231738048) (bl := 6231738151) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_32_16_triple ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem c2Risk_32_16_triple :
    FrontierRiskBounds 32 ((actualGain : ℝ)) (integerPrior c2PriorWeights_32_16_triple) 0.06231737945 0.06231738404 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_32_16_triple)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 6231738045 / 10^11) (b := 6231738154 / 10^11)
    (δ := 2 / 10^12) (e := 1 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [actualGain, Set.mem_Icc]
  · norm_num [refGain, Set.mem_Icc]
  · norm_num [actualGain, refGain, abs_sub_le_iff]
  · norm_num
  · norm_num

end Paper
