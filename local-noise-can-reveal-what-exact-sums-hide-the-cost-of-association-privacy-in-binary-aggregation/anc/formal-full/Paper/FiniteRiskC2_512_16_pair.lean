import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskC2_512_16_pairChecks
import Paper.FinitePair16Channel

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

namespace Paper
open ScalarRisk


private def refGain : ℚ := 6944012 / 18821861

private theorem checked_reference_half :
    (289869477 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (integerPrior c2PriorWeights_512_16_pair) refGain ∧
      ∀ r : Fin 513, r.val ≤ 256 → ratScalarPosteriorRisk 512 (integerPrior c2PriorWeights_512_16_pair) refGain r ≤ 289876358 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests_on (fun r => r.val ≤ 256)
    (a := 25765873) (b := 11877849) (s := 10^11) (al := 289869480) (bl := 289876355) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_512_16_pair ?_ c2PriorPredictive_512_16_pair ?_ ?_
    (by decide) c2BayesLower_512_16_pair ?_ ?_ ?_
  · rw [c2PriorWeights_sum_512_16_pair]
    decide
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · intro r hr
    by_cases h0 : r.val < 64
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 0) (len := 64)
        c2PriorWeights_512_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_512_16_pair c2GridFits_512_16_pair c2Chunk_512_16_pair_0
    by_cases h64 : r.val < 128
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 64) (len := 64)
        c2PriorWeights_512_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_512_16_pair c2GridFits_512_16_pair c2Chunk_512_16_pair_64
    by_cases h128 : r.val < 192
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 128) (len := 64)
        c2PriorWeights_512_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_512_16_pair c2GridFits_512_16_pair c2Chunk_512_16_pair_128
    by_cases h192 : r.val < 256
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 192) (len := 64)
        c2PriorWeights_512_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_512_16_pair c2GridFits_512_16_pair c2Chunk_512_16_pair_192
    exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 256) (len := 1)
      c2PriorWeights_512_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) c2GridWitness_512_16_pair c2GridFits_512_16_pair c2Chunk_512_16_pair_256
  · norm_num
  · norm_num

private theorem checked_reference :
    (289869477 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (integerPrior c2PriorWeights_512_16_pair) refGain ∧
      ∀ r, ratScalarPosteriorRisk 512 (integerPrior c2PriorWeights_512_16_pair) refGain r ≤ 289876358 / 10^11 :=
  ⟨checked_reference_half.1,
    ratScalarPosteriorRisk_le_of_half (by decide) refGain (integerPrior_reflect c2PriorWeights_symmetric_512_16_pair)
      _ checked_reference_half.2⟩

theorem c2Risk_512_16_pair :
    FrontierRiskBounds 512 pairGain16 (integerPrior c2PriorWeights_512_16_pair) 0.00289869476 0.00289877179 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_512_16_pair)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 289869477 / 10^11) (b := 289876358 / 10^11)
    (δ := 2 / 10^12) (e := 2049 / 500000000000) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · obtain ⟨h₀,h₁⟩ := pairGain16_bounds
    exact ⟨(by norm_num [FinitePair16.gainLo] : (0 : ℝ) ≤ FinitePair16.gainLo).trans h₀,
      h₁.trans (by norm_num [FinitePair16.gainHi])⟩
  · norm_num [refGain, Set.mem_Icc]
  · obtain ⟨h₀,h₁⟩ := pairGain16_bounds
    rw [abs_sub_le_iff]
    norm_num [refGain]
    norm_num only [FinitePair16.gainLo, FinitePair16.gainHi] at h₀ h₁
    constructor <;> linarith only [h₀,h₁]
  · norm_num
  · norm_num

end Paper

