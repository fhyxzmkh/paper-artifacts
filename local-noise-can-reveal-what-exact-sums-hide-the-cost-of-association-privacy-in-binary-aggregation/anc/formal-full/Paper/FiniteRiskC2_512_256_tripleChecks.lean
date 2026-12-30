import Paper.FiniteRiskC2_512_256_tripleChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_512_256_triple_0 :
    packedBinomialRewardUpperRange 512 10546897 9303964 72 180 (10^11) (10^11) 6692792726 0 64 c2Grid_512_256_triple = true := by
  decide +kernel

theorem c2Chunk_512_256_triple_64 :
    packedBinomialRewardUpperRange 512 10546897 9303964 72 180 (10^11) (10^11) 6692792726 64 64 c2Grid_512_256_triple = true := by
  decide +kernel

theorem c2Chunk_512_256_triple_128 :
    packedBinomialRewardUpperRange 512 10546897 9303964 72 180 (10^11) (10^11) 6692792726 128 64 c2Grid_512_256_triple = true := by
  decide +kernel

theorem c2Chunk_512_256_triple_192 :
    packedBinomialRewardUpperRange 512 10546897 9303964 72 180 (10^11) (10^11) 6692792726 192 64 c2Grid_512_256_triple = true := by
  decide +kernel

theorem c2Chunk_512_256_triple_256 :
    packedBinomialRewardUpperRange 512 10546897 9303964 72 180 (10^11) (10^11) 6692792726 256 1 c2Grid_512_256_triple = true := by
  decide +kernel

end Paper

