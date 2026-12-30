import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskC2_512_64_tripleChecks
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
    (2255466806 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (integerPrior c2PriorWeights_512_64_triple) refGain ∧
      ∀ r : Fin 513, r.val ≤ 256 → ratScalarPosteriorRisk 512 (integerPrior c2PriorWeights_512_64_triple) refGain r ≤ 2255474051 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests_on (fun r => r.val ≤ 256)
    (a := 17444705) (b := 13551979) (s := 10^11) (al := 2255466809) (bl := 2255474048) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_512_64_triple ?_ c2PriorPredictive_512_64_triple ?_ ?_
    (by decide) c2BayesLower_512_64_triple ?_ ?_ ?_
  · rw [c2PriorWeights_sum_512_64_triple]
    decide
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · intro r hr
    by_cases h0 : r.val < 64
    · exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_triple (by decide) c2Width_512_64_triple.2.2 (by decide)
        c2GridWitness_512_64_triple (by decide) (by decide) c2Chunk_512_64_triple_0 r (by omega) (by omega)
    by_cases h64 : r.val < 128
    · exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_triple (by decide) c2Width_512_64_triple.2.2 (by decide)
        c2GridWitness_512_64_triple (by decide) (by decide) c2Chunk_512_64_triple_64 r (by omega) (by omega)
    by_cases h128 : r.val < 192
    · exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_triple (by decide) c2Width_512_64_triple.2.2 (by decide)
        c2GridWitness_512_64_triple (by decide) (by decide) c2Chunk_512_64_triple_128 r (by omega) (by omega)
    by_cases h192 : r.val < 256
    · exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_triple (by decide) c2Width_512_64_triple.2.2 (by decide)
        c2GridWitness_512_64_triple (by decide) (by decide) c2Chunk_512_64_triple_192 r (by omega) (by omega)
    exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_triple (by decide) c2Width_512_64_triple.2.2 (by decide)
      c2GridWitness_512_64_triple (by decide) (by decide) c2Chunk_512_64_triple_256 r (by omega) (by omega)
  · norm_num
  · norm_num

private theorem checked_reference :
    (2255466806 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (integerPrior c2PriorWeights_512_64_triple) refGain ∧
      ∀ r, ratScalarPosteriorRisk 512 (integerPrior c2PriorWeights_512_64_triple) refGain r ≤ 2255474051 / 10^11 :=
  ⟨checked_reference_half.1,
    ratScalarPosteriorRisk_le_of_half (by decide) refGain (integerPrior_reflect c2PriorWeights_symmetric_512_64_triple)
      _ checked_reference_half.2⟩

theorem c2Risk_512_64_triple :
    FrontierRiskBounds 512 ((actualGain : ℝ)) (integerPrior c2PriorWeights_512_64_triple) 0.02255466805 0.02255474052 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_512_64_triple)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 2255466806 / 10^11) (b := 2255474051 / 10^11)
    (δ := 141 / 100000000000000000) (e := 29 / 10000000000000) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) checked_reference.1 checked_reference.2 ?_ ?_
  · norm_num [actualGain, Set.mem_Icc]
  · norm_num [refGain, Set.mem_Icc]
  · norm_num [actualGain, refGain, abs_sub_le_iff]
  · norm_num
  · norm_num

theorem table4_triple_rounded_upper_512 :
    (frontierPosteriorRisks 512 ((actualGain : ℝ)) (integerPrior c2PriorWeights_512_64_triple)).2 ∈
      Set.Ioo 0.0225545 0.0225555 :=
  frontierRisk_round_upper (c2Risk_512_64_triple) (by norm_num) (by norm_num)

end Paper
