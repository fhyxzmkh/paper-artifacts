import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FiniteFrontierRows256

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Paper
open ScalarRisk


private def actualGain : ℚ := 2504542246304623 / 40000000000000000

theorem finiteChannel_256_triple :
    FiniteFrontierCertificate 256 3 (actualGain : ℝ) := by
  simpa only [actualGain, Rat.cast_div, Rat.cast_ofNat] using frontierCertificate_256_3

/-- Finite prior with the archived solver's original nonzero support. -/
def c2PriorWeights_32_256_triple (r : Fin 33) : ℕ := if r.val = 0 then 1000000000000000 else if r.val = 32 then 1000000000000000 else 0

private def refGain : ℚ := 1242933 / 19850861

private theorem checked_reference :
    (22185513513 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 32
      (integerPrior c2PriorWeights_32_256_triple) refGain ∧
      ∀ r, ratScalarPosteriorRisk 32 (integerPrior c2PriorWeights_32_256_triple) refGain r ≤ 22185513520 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 10546897) (b := 9303964) (s := 10^11)
    (al := 22185513516) (bl := 22185513517) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_32_256_triple ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem c2Risk_32_256_triple :
    FrontierRiskBounds 32 ((actualGain : ℝ)) (integerPrior c2PriorWeights_32_256_triple) 0.22185513413 0.2218551377 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_32_256_triple)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 22185513513 / 10^11) (b := 22185513520 / 10^11)
    (δ := 2 / 10^12) (e := 1 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [actualGain, Set.mem_Icc]
  · norm_num [refGain, Set.mem_Icc]
  · norm_num [actualGain, refGain, abs_sub_le_iff]
  · norm_num
  · norm_num

end Paper
