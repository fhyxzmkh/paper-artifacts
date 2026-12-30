import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskC2_512_16_tripleChecks
import Paper.FiniteFrontierRows16

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

namespace Paper
open ScalarRisk

private def actualGain : ℚ := 5138150559735867 / 20000000000000000


private def refGain : ℚ := 2415795 / 9403364

private theorem checked_reference_half :
    (613136010 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (integerPrior c2PriorWeights_512_16_triple) refGain ∧
      ∀ r : Fin 513, r.val ≤ 256 → ratScalarPosteriorRisk 512 (integerPrior c2PriorWeights_512_16_triple) refGain r ≤ 613143069 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests_on (fun r => r.val ≤ 256)
    (a := 11819159) (b := 6987569) (s := 10^11) (al := 613136013) (bl := 613143066) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_512_16_triple ?_ c2PriorPredictive_512_16_triple ?_ ?_
    (by decide) c2BayesLower_512_16_triple ?_ ?_ ?_
  · rw [c2PriorWeights_sum_512_16_triple]
    decide
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · intro r hr
    by_cases h0 : r.val < 64
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 0) (len := 64)
        c2PriorWeights_512_16_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_512_16_triple c2GridFits_512_16_triple c2Chunk_512_16_triple_0
    by_cases h64 : r.val < 128
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 64) (len := 64)
        c2PriorWeights_512_16_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_512_16_triple c2GridFits_512_16_triple c2Chunk_512_16_triple_64
    by_cases h128 : r.val < 192
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 128) (len := 64)
        c2PriorWeights_512_16_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_512_16_triple c2GridFits_512_16_triple c2Chunk_512_16_triple_128
    by_cases h192 : r.val < 256
    · exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 192) (len := 64)
        c2PriorWeights_512_16_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) c2GridWitness_512_16_triple c2GridFits_512_16_triple c2Chunk_512_16_triple_192
    exact integralWeightedRisk_upper_of_packedBinomialReward (p := 72) (l := 180) (i := 256) (len := 1)
      c2PriorWeights_512_16_triple r (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) c2GridWitness_512_16_triple c2GridFits_512_16_triple c2Chunk_512_16_triple_256
  · norm_num
  · norm_num

private theorem checked_reference :
    (613136010 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (integerPrior c2PriorWeights_512_16_triple) refGain ∧
      ∀ r, ratScalarPosteriorRisk 512 (integerPrior c2PriorWeights_512_16_triple) refGain r ≤ 613143069 / 10^11 :=
  ⟨checked_reference_half.1,
    ratScalarPosteriorRisk_le_of_half (by decide) refGain (integerPrior_reflect c2PriorWeights_symmetric_512_16_triple)
      _ checked_reference_half.2⟩

theorem c2Risk_512_16_triple :
    FrontierRiskBounds 512 ((actualGain : ℝ)) (integerPrior c2PriorWeights_512_16_triple) 0.00613136009 0.0061314307 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_512_16_triple)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 613136010 / 10^11) (b := 613143069 / 10^11)
    (δ := 11 / 20000000000000000) (e := 57 / 50000000000000) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [actualGain, Set.mem_Icc]
  · norm_num [refGain, Set.mem_Icc]
  · norm_num [actualGain, refGain, abs_sub_le_iff]
  · norm_num
  · norm_num

end Paper
