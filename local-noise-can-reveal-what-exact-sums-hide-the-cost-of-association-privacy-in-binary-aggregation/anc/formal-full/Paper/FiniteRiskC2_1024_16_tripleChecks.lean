import Paper.FiniteRiskC2_1024_16_tripleLiteUpper0
import Paper.FiniteRiskC2_1024_16_tripleLiteUpper192
import Paper.FiniteRiskC2_1024_16_tripleLiteUpper384
import Paper.FiniteRiskPackedArithmeticBridge
import Paper.FiniteRiskC2_1024_16_tripleGridData
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_16_triple_0 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 0 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_0

theorem c2Chunk_1024_16_triple_32 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 32 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_32

theorem c2Chunk_1024_16_triple_64 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 64 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_64

theorem c2Chunk_1024_16_triple_96 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 96 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_96

theorem c2Chunk_1024_16_triple_128 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 128 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_128

theorem c2Chunk_1024_16_triple_160 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 160 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_160

theorem c2Chunk_1024_16_triple_192 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 192 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_192

theorem c2Chunk_1024_16_triple_224 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 224 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_224

theorem c2Chunk_1024_16_triple_256 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 256 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_256

theorem c2Chunk_1024_16_triple_288 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 288 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_288

theorem c2Chunk_1024_16_triple_320 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 320 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_320

theorem c2Chunk_1024_16_triple_352 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 352 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_352

theorem c2Chunk_1024_16_triple_384 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 384 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_384

theorem c2Chunk_1024_16_triple_416 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 416 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_416

theorem c2Chunk_1024_16_triple_448 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 448 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_448

theorem c2Chunk_1024_16_triple_480 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 480 32 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_480

theorem c2Chunk_1024_16_triple_512 :
    packedBinomialRewardUpperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 512 1 c2Grid_1024_16_triple = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_triple_512

end Paper
