import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FiniteRiskOrder4Table4

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Paper

open ScalarRisk

/-- An exact symmetric integer prior from the support of the frozen finite solver. -/
def table4_four_weights_128 (r : Fin 129) : ℕ :=
  if r.val = 0 then 719967987990043 else if r.val = 64 then 560064024019914 else if r.val = 128 then 719967987990043 else 0

private def gainRef : ℚ := 361391 / 2879414

private theorem checked_reference :
    (6629367390 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 128
      (integerPrior table4_four_weights_128) gainRef ∧
      ∀ r, ratScalarPosteriorRisk 128 (integerPrior table4_four_weights_128) gainRef r ≤ 6629367445 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 3240805) (b := 2518023) (s := 10^11)
    (al := 6629367393) (bl := 6629367442) (den := 10^11)
    (by decide) (by decide) (by decide) table4_four_weights_128 ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [gainRef]
  · norm_num [gainRef, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem table4_four_risk_128 :
    FrontierRiskBounds 128 ((table4_order4_gain : ℝ)) (integerPrior table4_four_weights_128) 0.0662936639 0.06629368445 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior table4_four_weights_128)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := gainRef) (a := 6629367390 / 10^11) (b := 6629367445 / 10^11)
    (δ := 2 / 10^12) (e := 2 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [table4_order4_gain, Set.mem_Icc]
  · norm_num [gainRef, Set.mem_Icc]
  · norm_num [table4_order4_gain, gainRef, abs_sub_le_iff]
  · norm_num
  · norm_num

theorem table4_four_rounded_upper_128 :
    (frontierPosteriorRisks 128 ((table4_order4_gain : ℝ)) (integerPrior table4_four_weights_128)).2 ∈
      Set.Ioo 0.0662935 0.0662945 :=
  frontierRisk_round_upper (table4_four_risk_128) (by norm_num) (by norm_num)

end Paper
