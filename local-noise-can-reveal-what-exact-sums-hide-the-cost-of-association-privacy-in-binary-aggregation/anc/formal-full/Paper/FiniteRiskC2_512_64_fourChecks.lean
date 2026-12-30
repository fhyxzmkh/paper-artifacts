import Paper.FiniteRiskC2_512_64_fourGrid

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2BayesLower_512_64_four :
    (∑ r, (c2PriorWeights_512_64_four r : ℤ) * integralWeightedRisk 512 3240805 2518023 (10^11) c2PriorWeights_512_64_four r) * (10^11 : ℕ) ≥
      (2257811162 : ℤ) * (∑ r, c2PriorWeights_512_64_four r : ℕ) * (((3240805+2518023 : ℕ) : ℤ)^512 * ((512 : ℤ)*(10^11 : ℕ))^2) := by
  rw [← packedWeightedBayesNumeratorGrid_eq c2PriorWeights_512_64_four c2Width_512_64_four.2.2 (by decide) c2GridWitness_512_64_four]
  decide +kernel

theorem c2Chunk_512_64_four_0 :
    packedWeightedUpperChunkGrid 512 3240805 2518023 11558 (10^11) (10^11) 2257818186 0 64 c2Grid_512_64_four = true := by
  decide +kernel

theorem c2Chunk_512_64_four_64 :
    packedWeightedUpperChunkGrid 512 3240805 2518023 11558 (10^11) (10^11) 2257818186 64 64 c2Grid_512_64_four = true := by
  decide +kernel

theorem c2Chunk_512_64_four_128 :
    packedWeightedUpperChunkGrid 512 3240805 2518023 11558 (10^11) (10^11) 2257818186 128 64 c2Grid_512_64_four = true := by
  decide +kernel

theorem c2Chunk_512_64_four_192 :
    packedWeightedUpperChunkGrid 512 3240805 2518023 11558 (10^11) (10^11) 2257818186 192 64 c2Grid_512_64_four = true := by
  decide +kernel

theorem c2Chunk_512_64_four_256 :
    packedWeightedUpperChunkGrid 512 3240805 2518023 11558 (10^11) (10^11) 2257818186 256 1 c2Grid_512_64_four = true := by
  decide +kernel

end Paper

