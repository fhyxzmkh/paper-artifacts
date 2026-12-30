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

/-- Finite prior with the archived solver's original nonzero support. -/
def c2PriorWeights_128_16_four (r : Fin 129) : ℕ := if r.val = 0 then 362019783559948 else if r.val = 40 then 385180732412358 else if r.val = 41 then 146962074906214 else if r.val = 64 then 211674818242960 else if r.val = 87 then 146962074906214 else if r.val = 88 then 385180732412358 else if r.val = 128 then 362019783559948 else 0

private def refGain : ℚ := 4782251 / 18813231

private theorem checked_reference :
    (2122503954 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 128
      (integerPrior c2PriorWeights_128_16_four) refGain ∧
      ∀ r, ratScalarPosteriorRisk 128 (integerPrior c2PriorWeights_128_16_four) refGain r ≤ 2122504771 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 11797741) (b := 7015490) (s := 10^11)
    (al := 2122503957) (bl := 2122504768) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_128_16_four ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem c2Risk_128_16_four :
    FrontierRiskBounds 128 ((actualGain : ℝ)) (integerPrior c2PriorWeights_128_16_four) 0.02122503854 0.02122505271 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_128_16_four)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 2122503954 / 10^11) (b := 2122504771 / 10^11)
    (δ := 2 / 10^12) (e := 2 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [actualGain, Set.mem_Icc]
  · norm_num [refGain, Set.mem_Icc]
  · norm_num [actualGain, refGain, abs_sub_le_iff]
  · norm_num
  · norm_num

end Paper
