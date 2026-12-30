import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FiniteRiskThresholdGain

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Paper

open ScalarRisk

/-- An exact symmetric integer prior from the support of the frozen finite solver. -/
def table4_cap_weights_128 (r : Fin 129) : ℕ :=
  if r.val = 0 then 520267595423651 else if r.val = 50 then 400397579812624 else if r.val = 51 then 79334824763725 else if r.val = 77 then 79334824763725 else if r.val = 78 then 400397579812624 else if r.val = 128 then 520267595423651 else 0

private def gainRef : ℚ := 2353933 / 12503169

private theorem checked_reference :
    (3548764257 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 128
      (integerPrior table4_cap_weights_128) gainRef ∧
      ∀ r, ratScalarPosteriorRisk 128 (integerPrior table4_cap_weights_128) gainRef r ≤ 3548764276 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 7428551) (b := 5074618) (s := 10^11)
    (al := 3548764260) (bl := 3548764273) (den := 10^11)
    (by decide) (by decide) (by decide) table4_cap_weights_128 ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [gainRef]
  · norm_num [gainRef, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem table4_cap_risk_128 (t : Fin 64) :
    FrontierRiskBounds 128 ((tableThresholdMask 64 4 39).gain t) (integerPrior table4_cap_weights_128) 0.03548763257 0.03548765276 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior table4_cap_weights_128)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := gainRef) (a := 3548764257 / 10^11) (b := 3548764276 / 10^11)
    (δ := 2 / 10^12) (e := 2 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · obtain ⟨h₀,h₁⟩ := table4_threshold_gain_bounds t
    exact ⟨(by norm_num : (0 : ℝ) ≤ 0.188266910572).trans h₀, h₁.trans (by norm_num)⟩
  · norm_num [gainRef, Set.mem_Icc]
  · obtain ⟨h₀,h₁⟩ := table4_threshold_gain_bounds t
    rw [abs_sub_le_iff]
    norm_num [gainRef]
    constructor <;> linarith only [h₀,h₁]
  · norm_num
  · norm_num

theorem table4_cap_rounded_upper_128 (t : Fin 64) :
    (frontierPosteriorRisks 128 ((tableThresholdMask 64 4 39).gain t) (integerPrior table4_cap_weights_128)).2 ∈
      Set.Ioo 0.0354875 0.0354885 :=
  frontierRisk_round_upper (table4_cap_risk_128 t) (by norm_num) (by norm_num)

end Paper
