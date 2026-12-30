import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FiniteFrontierRows16

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Paper
open ScalarRisk


private def actualGain : ℚ := 2541961558862501 / 10000000000000000

theorem finiteChannel_16_four :
    FiniteFrontierCertificate 16 4 (actualGain : ℝ) := by
  simpa only [actualGain, Rat.cast_div, Rat.cast_ofNat] using frontierCertificate_16_4

/-- Finite prior with the archived solver's original nonzero support. -/
def c2PriorWeights_32_16_four (r : Fin 33) : ℕ := if r.val = 0 then 707847721803571 else if r.val = 16 then 584304556392858 else if r.val = 32 then 707847721803571 else 0

private def refGain : ℚ := 4782251 / 18813231

private theorem checked_reference :
    (6333980164 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 32
      (integerPrior c2PriorWeights_32_16_four) refGain ∧
      ∀ r, ratScalarPosteriorRisk 32 (integerPrior c2PriorWeights_32_16_four) refGain r ≤ 6333980274 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 11797741) (b := 7015490) (s := 10^11)
    (al := 6333980167) (bl := 6333980271) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_32_16_four ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem c2Risk_32_16_four :
    FrontierRiskBounds 32 ((actualGain : ℝ)) (integerPrior c2PriorWeights_32_16_four) 0.06333980064 0.06333980524 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_32_16_four)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 6333980164 / 10^11) (b := 6333980274 / 10^11)
    (δ := 2 / 10^12) (e := 1 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [actualGain, Set.mem_Icc]
  · norm_num [refGain, Set.mem_Icc]
  · norm_num [actualGain, refGain, abs_sub_le_iff]
  · norm_num
  · norm_num

end Paper
