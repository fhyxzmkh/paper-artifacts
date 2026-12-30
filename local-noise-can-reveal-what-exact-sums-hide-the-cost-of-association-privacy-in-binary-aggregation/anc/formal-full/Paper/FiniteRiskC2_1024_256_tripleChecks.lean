import Paper.FiniteRiskC2_1024_256_tripleChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_256_triple_0 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 0 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_32 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 32 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_64 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 64 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_96 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 96 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_128 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 128 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_160 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 160 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_192 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 192 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_224 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 224 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_256 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 256 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_288 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 288 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_320 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 320 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_352 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 352 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_384 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 384 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_416 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 416 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_448 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 448 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_480 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 480 32 c2Grid_1024_256_triple = true := by
  decide +kernel

theorem c2Chunk_1024_256_triple_512 :
    packedBinomialRewardUpperRange 1024 10546897 9303964 72 180 (10^11) (10^11) 4007004144 512 1 c2Grid_1024_256_triple = true := by
  decide +kernel

end Paper
