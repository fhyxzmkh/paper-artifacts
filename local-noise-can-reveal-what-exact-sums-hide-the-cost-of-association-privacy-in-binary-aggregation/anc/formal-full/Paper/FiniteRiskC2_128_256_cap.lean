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
def c2PriorWeights_128_256_cap (r : Fin 129) : ℕ := if r.val = 0 then 981237632118550 else if r.val = 64 then 37524735762900 else if r.val = 128 then 981237632118550 else 0

private def refGain : ℚ := 406111 / 4291356

private theorem checked_reference :
    (10110050942 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 128
      (integerPrior c2PriorWeights_128_256_cap) refGain ∧
      ∀ r, ratScalarPosteriorRisk 128 (integerPrior c2PriorWeights_128_256_cap) refGain r ≤ 10110050958 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests (a := 4697467) (b := 3885245) (s := 10^11)
    (al := 10110050945) (bl := 10110050955) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_128_256_cap ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_ ?_
  · decide +kernel
  · exact weightedPredictive_positive_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · rw [← fastWeightedBayesNumerator_eq (by decide)]
    decide +kernel
  · exact weightedRiskUpper_of_fastCheck (by decide) _ (by decide +kernel)
  · norm_num
  · norm_num

theorem c2Risk_128_256_cap (t : Fin 256) :
    FrontierRiskBounds 128 ((tableThresholdMask 256 4 141).gain t) (integerPrior c2PriorWeights_128_256_cap) 0.10110050842 0.10110051458 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_128_256_cap)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 10110050942 / 10^11) (b := 10110050958 / 10^11)
    (δ := 2 / 10^12) (e := 2 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · obtain ⟨h₀,h₁⟩ := finiteThresholdGain_256 t
    exact ⟨(by norm_num : (0 : ℝ) ≤ 0.094634656270).trans h₀, h₁.trans (by norm_num)⟩
  · norm_num [refGain, Set.mem_Icc]
  · obtain ⟨h₀,h₁⟩ := finiteThresholdGain_256 t
    rw [abs_sub_le_iff]
    norm_num [refGain]
    constructor <;> linarith only [h₀,h₁]
  · norm_num
  · norm_num

end Paper
