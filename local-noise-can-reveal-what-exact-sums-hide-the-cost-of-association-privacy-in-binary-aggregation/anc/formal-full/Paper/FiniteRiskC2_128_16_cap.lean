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
def c2PriorWeights_128_16_cap (r : Fin 129) : ℕ := if r.val = 0 then 197704193659993 else if r.val = 26 then 16082028768575 else if r.val = 27 then 342645432017315 else if r.val = 49 then 21997552128514 else if r.val = 52 then 421570793425602 else if r.val = 76 then 421570793425602 else if r.val = 79 then 21997552128514 else if r.val = 101 then 342645432017315 else if r.val = 102 then 16082028768575 else if r.val = 128 then 197704193659993 else 0

private def refGain : ℚ := 991748 / 2677597

private theorem checked_reference :
    (1033100065 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 128
      (integerPrior c2PriorWeights_128_16_cap) refGain ∧
      ∀ r, ratScalarPosteriorRisk 128 (integerPrior c2PriorWeights_128_16_cap) refGain r ≤ 1033110392 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 3669345) (b := 1685849) (s := 10^11)
    (al := 1033100068) (bl := 1033110389) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_128_16_cap ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem c2Risk_128_16_cap (t : Fin 16) :
    FrontierRiskBounds 128 ((tableThresholdMask 16 4 11).gain t) (integerPrior c2PriorWeights_128_16_cap) 0.01033099965 0.01033110892 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_128_16_cap)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 1033100065 / 10^11) (b := 1033110392 / 10^11)
    (δ := 2 / 10^12) (e := 2 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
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
