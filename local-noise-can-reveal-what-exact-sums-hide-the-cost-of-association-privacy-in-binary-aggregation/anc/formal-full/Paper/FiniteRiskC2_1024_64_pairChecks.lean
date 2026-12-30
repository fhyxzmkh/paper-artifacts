import Paper.FiniteRiskC2_1024_64_pairChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_64_pair_0 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 0 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_32 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 32 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_64 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 64 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_96 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 96 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_128 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 128 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_160 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 160 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_192 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 192 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_224 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 224 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_256 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 256 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_288 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 288 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_320 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 320 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_352 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 352 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_384 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 384 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_416 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 416 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_448 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 448 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_480 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 480 32 c2Grid_1024_64_pair = true := by
  decide +kernel

theorem c2Chunk_1024_64_pair_512 :
    packedBinomialRewardUpperRange 1024 14735343 10068971 72 180 (10^11) (10^11) 592101128 512 1 c2Grid_1024_64_pair = true := by
  decide +kernel

end Paper

