import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskC2_1024_64_tripleChecks
import Paper.FiniteFrontierRows64

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

namespace Paper
open ScalarRisk

private def actualGain : ℚ := 125585240021157 / 1000000000000000


private def refGain : ℚ := 1946363 / 15498342

private theorem checked_reference_half :
    (1246183973 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 1024 (integerPrior c2PriorWeights_1024_64_triple) refGain ∧
      ∀ r : Fin 1025, r.val ≤ 512 → ratScalarPosteriorRisk 1024 (integerPrior c2PriorWeights_1024_64_triple) refGain r ≤ 1246190803 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests_on (fun r => r.val ≤ 512)
    (a := 17444705) (b := 13551979) (s := 10^11) (al := 1246183976) (bl := 1246190800) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_1024_64_triple ?_ c2PriorPredictive_1024_64_triple ?_ ?_
    (by decide) c2BayesLower_1024_64_triple ?_ ?_ ?_
  · rw [c2PriorWeights_sum_1024_64_triple]
    decide
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · intro r hr
    by_cases h0 : r.val < 32
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 0) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_0
    by_cases h32 : r.val < 64
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 32) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_32
    by_cases h64 : r.val < 96
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 64) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_64
    by_cases h96 : r.val < 128
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 96) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_96
    by_cases h128 : r.val < 160
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 128) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_128
    by_cases h160 : r.val < 192
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 160) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_160
    by_cases h192 : r.val < 224
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 192) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_192
    by_cases h224 : r.val < 256
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 224) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_224
    by_cases h256 : r.val < 288
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 256) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_256
    by_cases h288 : r.val < 320
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 288) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_288
    by_cases h320 : r.val < 352
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 320) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_320
    by_cases h352 : r.val < 384
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 352) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_352
    by_cases h384 : r.val < 416
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 384) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_384
    by_cases h416 : r.val < 448
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 416) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_416
    by_cases h448 : r.val < 480
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 448) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_448
    by_cases h480 : r.val < 512
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 480) (len := 32)
        c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_480
    exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 512) (len := 1)
      c2PriorWeights_1024_64_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) c2GridWitness_1024_64_triple c2GridFits_1024_64_triple c2Chunk_1024_64_triple_512
  · norm_num
  · norm_num

private theorem checked_reference :
    (1246183973 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 1024 (integerPrior c2PriorWeights_1024_64_triple) refGain ∧
      ∀ r, ratScalarPosteriorRisk 1024 (integerPrior c2PriorWeights_1024_64_triple) refGain r ≤ 1246190803 / 10^11 :=
  ⟨checked_reference_half.1,
    ratScalarPosteriorRisk_le_of_half (by decide) refGain (integerPrior_reflect c2PriorWeights_symmetric_1024_64_triple)
      _ checked_reference_half.2⟩

theorem c2Risk_1024_64_triple :
    FrontierRiskBounds 1024 ((actualGain : ℝ)) (integerPrior c2PriorWeights_1024_64_triple) 0.01246183972 0.01246190805 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_1024_64_triple)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 1246183973 / 10^11) (b := 1246190803 / 10^11)
    (δ := 141 / 100000000000000000) (e := 579 / 100000000000000) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [actualGain, Set.mem_Icc]
  · norm_num [refGain, Set.mem_Icc]
  · norm_num [actualGain, refGain, abs_sub_le_iff]
  · norm_num
  · norm_num

theorem table4_triple_rounded_upper_1024 :
    (frontierPosteriorRisks 1024 ((actualGain : ℝ)) (integerPrior c2PriorWeights_1024_64_triple)).2 ∈
      Set.Ioo 0.0124615 0.0124625 :=
  frontierRisk_round_upper (c2Risk_1024_64_triple) (by norm_num) (by norm_num)

end Paper
