import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskC2_1024_64_capChecks
import Paper.FiniteThresholdRows

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

namespace Paper
open ScalarRisk



private def refGain : ℚ := 2353933 / 12503169

private theorem checked_reference_half :
    (591260254 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 1024 (integerPrior c2PriorWeights_1024_64_cap) refGain ∧
      ∀ r : Fin 1025, r.val ≤ 512 → ratScalarPosteriorRisk 1024 (integerPrior c2PriorWeights_1024_64_cap) refGain r ≤ 591265076 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests_on (fun r => r.val ≤ 512)
    (a := 7428551) (b := 5074618) (s := 10^11) (al := 591260257) (bl := 591265073) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_1024_64_cap ?_ c2PriorPredictive_1024_64_cap ?_ ?_
    (by decide) c2BayesLower_1024_64_cap ?_ ?_ ?_
  · rw [c2PriorWeights_sum_1024_64_cap]
    decide
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · intro r hr
    by_cases h0 : r.val < 32
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 0) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_0
    by_cases h32 : r.val < 64
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 32) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_32
    by_cases h64 : r.val < 96
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 64) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_64
    by_cases h96 : r.val < 128
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 96) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_96
    by_cases h128 : r.val < 160
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 128) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_128
    by_cases h160 : r.val < 192
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 160) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_160
    by_cases h192 : r.val < 224
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 192) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_192
    by_cases h224 : r.val < 256
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 224) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_224
    by_cases h256 : r.val < 288
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 256) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_256
    by_cases h288 : r.val < 320
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 288) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_288
    by_cases h320 : r.val < 352
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 320) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_320
    by_cases h352 : r.val < 384
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 352) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_352
    by_cases h384 : r.val < 416
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 384) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_384
    by_cases h416 : r.val < 448
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 416) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_416
    by_cases h448 : r.val < 480
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 448) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_448
    by_cases h480 : r.val < 512
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 480) (len := 32)
        c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_480
    exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 512) (len := 1)
      c2PriorWeights_1024_64_cap r (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) c2GridWitness_1024_64_cap c2GridFits_1024_64_cap c2Chunk_1024_64_cap_512
  · norm_num
  · norm_num

private theorem checked_reference :
    (591260254 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 1024 (integerPrior c2PriorWeights_1024_64_cap) refGain ∧
      ∀ r, ratScalarPosteriorRisk 1024 (integerPrior c2PriorWeights_1024_64_cap) refGain r ≤ 591265076 / 10^11 :=
  ⟨checked_reference_half.1,
    ratScalarPosteriorRisk_le_of_half (by decide) refGain (integerPrior_reflect c2PriorWeights_symmetric_1024_64_cap)
      _ checked_reference_half.2⟩

theorem c2Risk_1024_64_cap (t : Fin 64) :
    FrontierRiskBounds 1024 ((tableThresholdMask 64 4 39).gain t) (integerPrior c2PriorWeights_1024_64_cap) 0.00591260251 0.00591266717 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_1024_64_cap)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 591260254 / 10^11) (b := 591265076 / 10^11)
    (δ := 1 / 500000000000) (e := 409601 / 50000000000000) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · obtain ⟨h₀,h₁⟩ := table4_threshold_gain_bounds t
    exact ⟨(by norm_num : (0 : ℝ) ≤ 0.188266910572).trans h₀,h₁.trans (by norm_num)⟩
  · norm_num [refGain, Set.mem_Icc]
  · obtain ⟨h₀,h₁⟩ := table4_threshold_gain_bounds t
    rw [abs_sub_le_iff]
    norm_num [refGain]
    constructor <;> linarith only [h₀,h₁]
  · norm_num
  · norm_num

theorem table4_cap_rounded_upper_1024 (t : Fin 64) :
    (frontierPosteriorRisks 1024 ((tableThresholdMask 64 4 39).gain t) (integerPrior c2PriorWeights_1024_64_cap)).2 ∈
      Set.Ioo 0.0059125 0.0059135 :=
  frontierRisk_round_upper (c2Risk_1024_64_cap t) (by norm_num) (by norm_num)

end Paper
