import Paper.FiniteRiskC2_1024_64_tripleChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_64_triple_0 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 0 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_32 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 32 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_64 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 64 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_96 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 96 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_128 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 128 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_160 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 160 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_192 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 192 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_224 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 224 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_256 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 256 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_288 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 288 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_320 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 320 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_352 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 352 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_384 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 384 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_416 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 416 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_448 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 448 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_480 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 480 32 c2Grid_1024_64_triple = true := by
  decide +kernel

theorem c2Chunk_1024_64_triple_512 :
    packedBinomialRewardUpperRange 1024 17444705 13551979 72 180 (10^11) (10^11) 1246190800 512 1 c2Grid_1024_64_triple = true := by
  decide +kernel

end Paper

