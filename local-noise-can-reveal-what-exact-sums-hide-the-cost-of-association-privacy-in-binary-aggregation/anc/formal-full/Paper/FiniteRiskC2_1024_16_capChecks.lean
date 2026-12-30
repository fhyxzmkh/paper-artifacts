import Paper.FiniteRiskC2_1024_16_capChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_16_cap_0 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 0 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_32 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 32 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_64 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 64 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_96 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 96 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_128 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 128 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_160 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 160 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_192 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 192 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_224 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 224 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_256 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 256 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_288 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 288 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_320 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 320 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_352 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 352 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_384 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 384 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_416 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 416 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_448 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 448 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_480 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 480 32 c2Grid_1024_16_cap = true := by
  decide +kernel

theorem c2Chunk_1024_16_cap_512 :
    packedBinomialRewardUpperRange 1024 3669345 1685849 72 180 (10^11) (10^11) 147733205 512 1 c2Grid_1024_16_cap = true := by
  decide +kernel

end Paper

