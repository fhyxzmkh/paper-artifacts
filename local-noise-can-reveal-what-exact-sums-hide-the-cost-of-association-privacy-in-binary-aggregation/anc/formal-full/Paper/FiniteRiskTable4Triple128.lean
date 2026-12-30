import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FiniteRiskOrder3Table4

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Paper

open ScalarRisk

/-- An exact symmetric integer prior from the support of the frozen finite solver. -/
def table4_triple_weights_128 (r : Fin 129) : ℕ :=
  if r.val = 0 then 719573541881476 else if r.val = 64 then 560852916237048 else if r.val = 128 then 719573541881476 else 0

private def gainRef : ℚ := 1946363 / 15498342

private theorem checked_reference :
    (6623464172 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 128
      (integerPrior table4_triple_weights_128) gainRef ∧
      ∀ r, ratScalarPosteriorRisk 128 (integerPrior table4_triple_weights_128) gainRef r ≤ 6623464227 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 17444705) (b := 13551979) (s := 10^11)
    (al := 6623464175) (bl := 6623464224) (den := 10^11)
    (by decide) (by decide) (by decide) table4_triple_weights_128 ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [gainRef]
  · norm_num [gainRef, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem table4_triple_risk_128 :
    FrontierRiskBounds 128 ((table4_order3_gain : ℝ)) (integerPrior table4_triple_weights_128) 0.06623463172 0.06623465227 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior table4_triple_weights_128)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := gainRef) (a := 6623464172 / 10^11) (b := 6623464227 / 10^11)
    (δ := 2 / 10^12) (e := 2 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [table4_order3_gain, Set.mem_Icc]
  · norm_num [gainRef, Set.mem_Icc]
  · norm_num [table4_order3_gain, gainRef, abs_sub_le_iff]
  · norm_num
  · norm_num

theorem table4_triple_rounded_upper_128 :
    (frontierPosteriorRisks 128 ((table4_order3_gain : ℝ)) (integerPrior table4_triple_weights_128)).2 ∈
      Set.Ioo 0.0662345 0.0662355 :=
  frontierRisk_round_upper (table4_triple_risk_128) (by norm_num) (by norm_num)

end Paper
