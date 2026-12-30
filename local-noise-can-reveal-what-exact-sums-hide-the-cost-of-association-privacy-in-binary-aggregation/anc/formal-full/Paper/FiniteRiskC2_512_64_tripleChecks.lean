import Paper.FiniteRiskC2_512_64_tripleGrid

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2BayesLower_512_64_triple :
    (∑ r, (c2PriorWeights_512_64_triple r : ℤ) * integralWeightedRisk 512 17444705 13551979 (10^11) c2PriorWeights_512_64_triple r) * (10^11 : ℕ) ≥
      (2255466809 : ℤ) * (∑ r, c2PriorWeights_512_64_triple r : ℕ) * (((17444705+13551979 : ℕ) : ℤ)^512 * ((512 : ℤ)*(10^11 : ℕ))^2) := by
  rw [← packedWeightedBayesNumeratorGrid_eq c2PriorWeights_512_64_triple c2Width_512_64_triple.2.2 (by decide) c2GridWitness_512_64_triple]
  decide +kernel

theorem c2Chunk_512_64_triple_0 :
    packedWeightedUpperChunkGrid 512 17444705 13551979 12802 (10^11) (10^11) 2255474048 0 64 c2Grid_512_64_triple = true := by
  decide +kernel

theorem c2Chunk_512_64_triple_64 :
    packedWeightedUpperChunkGrid 512 17444705 13551979 12802 (10^11) (10^11) 2255474048 64 64 c2Grid_512_64_triple = true := by
  decide +kernel

theorem c2Chunk_512_64_triple_128 :
    packedWeightedUpperChunkGrid 512 17444705 13551979 12802 (10^11) (10^11) 2255474048 128 64 c2Grid_512_64_triple = true := by
  decide +kernel

theorem c2Chunk_512_64_triple_192 :
    packedWeightedUpperChunkGrid 512 17444705 13551979 12802 (10^11) (10^11) 2255474048 192 64 c2Grid_512_64_triple = true := by
  decide +kernel

theorem c2Chunk_512_64_triple_256 :
    packedWeightedUpperChunkGrid 512 17444705 13551979 12802 (10^11) (10^11) 2255474048 256 1 c2Grid_512_64_triple = true := by
  decide +kernel

end Paper

