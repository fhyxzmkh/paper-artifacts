import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FiniteRiskOrder2Table4

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Paper

open ScalarRisk

/-- An exact symmetric integer prior from the support of the frozen finite solver. -/
def table4_pair_weights_128 (r : Fin 129) : ℕ :=
  if r.val = 0 then 520861743906423 else if r.val = 50 then 371315372077396 else if r.val = 51 then 107822884016181 else if r.val = 77 then 107822884016181 else if r.val = 78 then 371315372077396 else if r.val = 128 then 520861743906423 else 0

private def gainRef : ℚ := 2333186 / 12402157

private theorem checked_reference :
    (3553135885 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 128
      (integerPrior table4_pair_weights_128) gainRef ∧
      ∀ r, ratScalarPosteriorRisk 128 (integerPrior table4_pair_weights_128) gainRef r ≤ 3553135904 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 14735343) (b := 10068971) (s := 10^11)
    (al := 3553135888) (bl := 3553135901) (den := 10^11)
    (by decide) (by decide) (by decide) table4_pair_weights_128 ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [gainRef]
  · norm_num [gainRef, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem table4_pair_risk_128 :
    FrontierRiskBounds 128 ((table4_order2_gain : ℝ)) (integerPrior table4_pair_weights_128) 0.03553134885 0.03553136904 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior table4_pair_weights_128)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := gainRef) (a := 3553135885 / 10^11) (b := 3553135904 / 10^11)
    (δ := 2 / 10^12) (e := 2 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [table4_order2_gain, Set.mem_Icc]
  · norm_num [gainRef, Set.mem_Icc]
  · norm_num [table4_order2_gain, gainRef, abs_sub_le_iff]
  · norm_num
  · norm_num

theorem table4_pair_rounded_upper_128 :
    (frontierPosteriorRisks 128 ((table4_order2_gain : ℝ)) (integerPrior table4_pair_weights_128)).2 ∈
      Set.Ioo 0.0355305 0.0355315 :=
  frontierRisk_round_upper (table4_pair_risk_128) (by norm_num) (by norm_num)

end Paper
