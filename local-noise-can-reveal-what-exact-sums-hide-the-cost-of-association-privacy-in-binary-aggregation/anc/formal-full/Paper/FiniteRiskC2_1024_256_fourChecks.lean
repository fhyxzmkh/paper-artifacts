import Paper.FiniteRiskC2_1024_256_fourChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_256_four_0 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 0 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_32 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 32 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_64 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 64 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_96 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 96 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_128 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 128 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_160 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 160 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_192 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 192 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_224 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 224 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_256 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 256 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_288 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 288 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_320 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 320 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_352 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 352 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_384 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 384 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_416 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 416 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_448 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 448 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_480 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 480 32 c2Grid_1024_256_four = true := by
  decide +kernel

theorem c2Chunk_1024_256_four_512 :
    packedBinomialRewardUpperRange 1024 10492723 9256441 72 180 (10^11) (10^11) 4008491514 512 1 c2Grid_1024_256_four = true := by
  decide +kernel

end Paper

