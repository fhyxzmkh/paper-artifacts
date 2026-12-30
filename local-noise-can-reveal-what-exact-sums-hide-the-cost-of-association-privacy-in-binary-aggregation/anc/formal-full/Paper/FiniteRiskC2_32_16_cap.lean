import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskWeightedEvaluator
import Paper.FiniteThresholdRows

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Paper
open ScalarRisk


/-- Finite prior with the archived solver's original nonzero support. -/
def c2PriorWeights_32_16_cap (r : Fin 33) : ℕ := if r.val = 0 then 504894838099048 else if r.val = 12 then 495105161900952 else if r.val = 20 then 495105161900952 else if r.val = 32 then 504894838099048 else 0

private def refGain : ℚ := 991748 / 2677597

private theorem checked_reference :
    (3362056968 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 32
      (integerPrior c2PriorWeights_32_16_cap) refGain ∧
      ∀ r, ratScalarPosteriorRisk 32 (integerPrior c2PriorWeights_32_16_cap) refGain r ≤ 3362056979 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 3669345) (b := 1685849) (s := 10^11)
    (al := 3362056971) (bl := 3362056976) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_32_16_cap ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem c2Risk_32_16_cap (t : Fin 16) :
    FrontierRiskBounds 32 ((tableThresholdMask 16 4 11).gain t) (integerPrior c2PriorWeights_32_16_cap) 0.03362056868 0.03362057229 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_32_16_cap)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 3362056968 / 10^11) (b := 3362056979 / 10^11)
    (δ := 2 / 10^12) (e := 1 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · obtain ⟨h₀,h₁⟩ := finiteThresholdGain_16 t
    exact ⟨(by norm_num : (0 : ℝ) ≤ 0.370387328637).trans h₀, h₁.trans (by norm_num)⟩
  · norm_num [refGain, Set.mem_Icc]
  · obtain ⟨h₀,h₁⟩ := finiteThresholdGain_16 t
    rw [abs_sub_le_iff]
    norm_num [refGain]
    constructor <;> linarith only [h₀,h₁]
  · norm_num
  · norm_num

end Paper
