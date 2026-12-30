import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskC2_512_64_capChecks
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
    (1105357501 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (integerPrior c2PriorWeights_512_64_cap) refGain ∧
      ∀ r : Fin 513, r.val ≤ 256 → ratScalarPosteriorRisk 512 (integerPrior c2PriorWeights_512_64_cap) refGain r ≤ 1105366500 / 10^11 := by
  refine ratWeightedRisk_bounds_of_integer_tests_on (fun r => r.val ≤ 256)
    (a := 7428551) (b := 5074618) (s := 10^11) (al := 1105357504) (bl := 1105366497) (den := 10^11)
    (by decide) (by decide) (by decide) c2PriorWeights_512_64_cap ?_ c2PriorPredictive_512_64_cap ?_ ?_
    (by decide) c2BayesLower_512_64_cap ?_ ?_ ?_
  · rw [c2PriorWeights_sum_512_64_cap]
    decide
  · norm_num [refGain]
  · norm_num [refGain, Set.mem_Icc]
  · intro r hr
    by_cases h0 : r.val < 64
    · exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_cap (by decide) c2Width_512_64_cap.2.2 (by decide)
        c2GridWitness_512_64_cap (by decide) (by decide) c2Chunk_512_64_cap_0 r (by omega) (by omega)
    by_cases h64 : r.val < 128
    · exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_cap (by decide) c2Width_512_64_cap.2.2 (by decide)
        c2GridWitness_512_64_cap (by decide) (by decide) c2Chunk_512_64_cap_64 r (by omega) (by omega)
    by_cases h128 : r.val < 192
    · exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_cap (by decide) c2Width_512_64_cap.2.2 (by decide)
        c2GridWitness_512_64_cap (by decide) (by decide) c2Chunk_512_64_cap_128 r (by omega) (by omega)
    by_cases h192 : r.val < 256
    · exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_cap (by decide) c2Width_512_64_cap.2.2 (by decide)
        c2GridWitness_512_64_cap (by decide) (by decide) c2Chunk_512_64_cap_192 r (by omega) (by omega)
    exact integralWeightedRisk_upper_of_packedChunkGrid c2PriorWeights_512_64_cap (by decide) c2Width_512_64_cap.2.2 (by decide)
      c2GridWitness_512_64_cap (by decide) (by decide) c2Chunk_512_64_cap_256 r (by omega) (by omega)
  · norm_num
  · norm_num

private theorem checked_reference :
    (1105357501 / 10^11 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (integerPrior c2PriorWeights_512_64_cap) refGain ∧
      ∀ r, ratScalarPosteriorRisk 512 (integerPrior c2PriorWeights_512_64_cap) refGain r ≤ 1105366500 / 10^11 :=
  ⟨checked_reference_half.1,
    ratScalarPosteriorRisk_le_of_half (by decide) refGain (integerPrior_reflect c2PriorWeights_symmetric_512_64_cap)
      _ checked_reference_half.2⟩

theorem c2Risk_512_64_cap (t : Fin 64) :
    FrontierRiskBounds 512 ((tableThresholdMask 64 4 39).gain t) (integerPrior c2PriorWeights_512_64_cap) 0.01105357498 0.01105367322 := by
  refine scalarPosteriorCertificate_of_rat (integerPrior c2PriorWeights_512_64_cap)
    (integerPrior_nonneg _) (integerPrior_sum _ (by decide +kernel))
    (g₀ := refGain) (a := 1105357501 / 10^11) (b := 1105366500 / 10^11)
    (δ := 1 / 500000000000) (e := 204801 / 50000000000000) ?_ ?_ (by norm_num) (by norm_num) ?_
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

theorem table4_cap_rounded_upper_512 (t : Fin 64) :
    (frontierPosteriorRisks 512 ((tableThresholdMask 64 4 39).gain t) (integerPrior c2PriorWeights_512_64_cap)).2 ∈
      Set.Ioo 0.0110535 0.0110545 :=
  frontierRisk_round_upper (c2Risk_512_64_cap t) (by norm_num) (by norm_num)

end Paper
