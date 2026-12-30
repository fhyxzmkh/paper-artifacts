import Paper.FiniteRiskC2_1024_64_fourChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_64_four_0 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 0 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_32 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 32 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_64 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 64 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_96 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 96 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_128 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 128 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_160 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 160 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_192 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 192 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_224 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 224 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_256 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 256 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_288 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 288 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_320 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 320 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_352 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 352 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_384 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 384 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_416 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 416 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_448 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 448 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_480 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 480 32 c2Grid_1024_64_four = true := by
  decide +kernel

theorem c2Chunk_1024_64_four_512 :
    packedBinomialRewardUpperRange 1024 3240805 2518023 72 180 (10^11) (10^11) 1247546329 512 1 c2Grid_1024_64_four = true := by
  decide +kernel

end Paper

