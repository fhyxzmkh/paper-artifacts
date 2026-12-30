import Paper.FiniteRiskC2_512_64_pairGrid

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2BayesLower_512_64_pair :
    (∑ r, (c2PriorWeights_512_64_pair r : ℤ) * integralWeightedRisk 512 14735343 10068971 (10^11) c2PriorWeights_512_64_pair r) * (10^11 : ℕ) ≥
      (1106857948 : ℤ) * (∑ r, c2PriorWeights_512_64_pair r : ℕ) * (((14735343+10068971 : ℕ) : ℤ)^512 * ((512 : ℤ)*(10^11 : ℕ))^2) := by
  rw [← packedWeightedBayesNumeratorGrid_eq c2PriorWeights_512_64_pair c2Width_512_64_pair.2.2 (by decide) c2GridWitness_512_64_pair]
  decide +kernel

theorem c2Chunk_512_64_pair_0 :
    packedWeightedUpperChunkGrid 512 14735343 10068971 12637 (10^11) (10^11) 1106867103 0 64 c2Grid_512_64_pair = true := by
  decide +kernel

theorem c2Chunk_512_64_pair_64 :
    packedWeightedUpperChunkGrid 512 14735343 10068971 12637 (10^11) (10^11) 1106867103 64 64 c2Grid_512_64_pair = true := by
  decide +kernel

theorem c2Chunk_512_64_pair_128 :
    packedWeightedUpperChunkGrid 512 14735343 10068971 12637 (10^11) (10^11) 1106867103 128 64 c2Grid_512_64_pair = true := by
  decide +kernel

theorem c2Chunk_512_64_pair_192 :
    packedWeightedUpperChunkGrid 512 14735343 10068971 12637 (10^11) (10^11) 1106867103 192 64 c2Grid_512_64_pair = true := by
  decide +kernel

theorem c2Chunk_512_64_pair_256 :
    packedWeightedUpperChunkGrid 512 14735343 10068971 12637 (10^11) (10^11) 1106867103 256 1 c2Grid_512_64_pair = true := by
  decide +kernel

end Paper

