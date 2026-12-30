import Paper.FiniteRiskC2_1024_64_capChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_64_cap_0 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 0 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_32 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 32 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_64 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 64 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_96 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 96 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_128 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 128 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_160 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 160 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_192 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 192 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_224 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 224 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_256 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 256 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_288 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 288 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_320 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 320 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_352 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 352 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_384 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 384 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_416 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 416 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_448 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 448 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_480 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 480 32 c2Grid_1024_64_cap = true := by
  decide +kernel

theorem c2Chunk_1024_64_cap_512 :
    packedBinomialRewardUpperRange 1024 7428551 5074618 72 180 (10^11) (10^11) 591265073 512 1 c2Grid_1024_64_cap = true := by
  decide +kernel

end Paper

