import Paper.FiniteRiskC2_1024_256_capChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_256_cap_0 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 0 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_32 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 32 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_64 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 64 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_96 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 96 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_128 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 128 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_160 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 160 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_192 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 192 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_224 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 224 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_256 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 256 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_288 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 288 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_320 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 320 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_352 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 352 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_384 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 384 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_416 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 416 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_448 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 448 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_480 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 480 32 c2Grid_1024_256_cap = true := by
  decide +kernel

theorem c2Chunk_1024_256_cap_512 :
    packedBinomialRewardUpperRange 1024 4697467 3885245 72 180 (10^11) (10^11) 2037548339 512 1 c2Grid_1024_256_cap = true := by
  decide +kernel

end Paper

