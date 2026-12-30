import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskC2_1024_16_pairChecks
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
    (149034239 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 1024 (integerPrior c2PriorWeights_1024_16_pair) refGain ∧
      ∀ r : Fin 1025, r.val ≤ 512 → ratScalarPosteriorRisk 1024 (integerPrior c2PriorWeights_1024_16_pair) refGain r ≤ 149042306 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests_on (fun r => r.val ≤ 512)
    (a := 25765873) (b := 11877849) (s := 10^11) (al := 149034242) (bl := 149042303) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_1024_16_pair ?_ c2PriorPredictive_1024_16_pair ?_ ?_
    (by decide) c2BayesLower_1024_16_pair ?_ ?_ ?_
  · rw [c2PriorWeights_sum_1024_16_pair]
    decide
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · intro r hr
    by_cases h0 : r.val < 32
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 0) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_0
    by_cases h32 : r.val < 64
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 32) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_32
    by_cases h64 : r.val < 96
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 64) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_64
    by_cases h96 : r.val < 128
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 96) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_96
    by_cases h128 : r.val < 160
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 128) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_128
    by_cases h160 : r.val < 192
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 160) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_160
    by_cases h192 : r.val < 224
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 192) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_192
    by_cases h224 : r.val < 256
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 224) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_224
    by_cases h256 : r.val < 288
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 256) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_256
    by_cases h288 : r.val < 320
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 288) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_288
    by_cases h320 : r.val < 352
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 320) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_320
    by_cases h352 : r.val < 384
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 352) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_352
    by_cases h384 : r.val < 416
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 384) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_384
    by_cases h416 : r.val < 448
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 416) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_416
    by_cases h448 : r.val < 480
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 448) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_448
    by_cases h480 : r.val < 512
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 480) (len := 32)
        c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_480
    exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 512) (len := 1)
      c2PriorWeights_1024_16_pair r (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) c2GridWitness_1024_16_pair c2GridFits_1024_16_pair c2Chunk_1024_16_pair_512
  · norm_num
  · norm_num

private theorem checked_reference :
    (149034239 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 1024 (integerPrior c2PriorWeights_1024_16_pair) refGain ∧
      ∀ r, ratScalarPosteriorRisk 1024 (integerPrior c2PriorWeights_1024_16_pair) refGain r ≤ 149042306 / 10^11 :=
  ⟨checked_reference_half.1,
    ratScalarPosteriorRisk_le_of_half (by decide) refGain (integerPrior_reflect c2PriorWeights_symmetric_1024_16_pair)
      _ checked_reference_half.2⟩

theorem c2Risk_1024_16_pair :
    FrontierRiskBounds 1024 pairGain16 (integerPrior c2PriorWeights_1024_16_pair) 0.00149034238 0.00149043946 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_1024_16_pair)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 149034239 / 10^11) (b := 149042306 / 10^11)
    (δ := 2 / 10^12) (e := 4097 / 500000000000) ?_ ?_ (by norm_num) (by norm_num) ?_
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

