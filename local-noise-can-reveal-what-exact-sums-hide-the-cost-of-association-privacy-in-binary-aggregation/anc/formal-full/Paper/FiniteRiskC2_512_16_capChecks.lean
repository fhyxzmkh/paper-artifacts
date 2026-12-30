import Paper.FiniteRiskC2_512_16_capChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_512_16_cap_0 :
    packedBinomialRewardUpperRange 512 3669345 1685849 72 180 (10^11) (10^11) 287379557 0 64 c2Grid_512_16_cap = true := by
  decide +kernel

theorem c2Chunk_512_16_cap_64 :
    packedBinomialRewardUpperRange 512 3669345 1685849 72 180 (10^11) (10^11) 287379557 64 64 c2Grid_512_16_cap = true := by
  decide +kernel

theorem c2Chunk_512_16_cap_128 :
    packedBinomialRewardUpperRange 512 3669345 1685849 72 180 (10^11) (10^11) 287379557 128 64 c2Grid_512_16_cap = true := by
  decide +kernel

theorem c2Chunk_512_16_cap_192 :
    packedBinomialRewardUpperRange 512 3669345 1685849 72 180 (10^11) (10^11) 287379557 192 64 c2Grid_512_16_cap = true := by
  decide +kernel

theorem c2Chunk_512_16_cap_256 :
    packedBinomialRewardUpperRange 512 3669345 1685849 72 180 (10^11) (10^11) 287379557 256 1 c2Grid_512_16_cap = true := by
  decide +kernel

end Paper

