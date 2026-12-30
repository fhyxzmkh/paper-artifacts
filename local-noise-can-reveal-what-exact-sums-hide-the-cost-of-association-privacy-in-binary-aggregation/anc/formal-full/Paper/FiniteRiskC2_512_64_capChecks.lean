import Paper.FiniteRiskC2_512_64_capGrid

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2BayesLower_512_64_cap :
    (∑ r, (c2PriorWeights_512_64_cap r : ℤ) * integralWeightedRisk 512 7428551 5074618 (10^11) c2PriorWeights_512_64_cap r) * (10^11 : ℕ) ≥
      (1105357504 : ℤ) * (∑ r, c2PriorWeights_512_64_cap r : ℕ) * (((7428551+5074618 : ℕ) : ℤ)^512 * ((512 : ℤ)*(10^11 : ℕ))^2) := by
  rw [← packedWeightedBayesNumeratorGrid_eq c2PriorWeights_512_64_cap c2Width_512_64_cap.2.2 (by decide) c2GridWitness_512_64_cap]
  decide +kernel

theorem c2Chunk_512_64_cap_0 :
    packedWeightedUpperChunkGrid 512 7428551 5074618 12131 (10^11) (10^11) 1105366497 0 64 c2Grid_512_64_cap = true := by
  decide +kernel

theorem c2Chunk_512_64_cap_64 :
    packedWeightedUpperChunkGrid 512 7428551 5074618 12131 (10^11) (10^11) 1105366497 64 64 c2Grid_512_64_cap = true := by
  decide +kernel

theorem c2Chunk_512_64_cap_128 :
    packedWeightedUpperChunkGrid 512 7428551 5074618 12131 (10^11) (10^11) 1105366497 128 64 c2Grid_512_64_cap = true := by
  decide +kernel

theorem c2Chunk_512_64_cap_192 :
    packedWeightedUpperChunkGrid 512 7428551 5074618 12131 (10^11) (10^11) 1105366497 192 64 c2Grid_512_64_cap = true := by
  decide +kernel

theorem c2Chunk_512_64_cap_256 :
    packedWeightedUpperChunkGrid 512 7428551 5074618 12131 (10^11) (10^11) 1105366497 256 1 c2Grid_512_64_cap = true := by
  decide +kernel

end Paper

