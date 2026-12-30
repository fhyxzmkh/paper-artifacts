import Paper.FiniteRiskC2_1024_16_fourLiteUpper0
import Paper.FiniteRiskC2_1024_16_fourLiteUpper192
import Paper.FiniteRiskC2_1024_16_fourLiteUpper384
import Paper.FiniteRiskPackedArithmeticBridge
import Paper.FiniteRiskC2_1024_16_fourGridData
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_16_four_0 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 0 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_0

theorem c2Chunk_1024_16_four_32 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 32 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_32

theorem c2Chunk_1024_16_four_64 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 64 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_64

theorem c2Chunk_1024_16_four_96 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 96 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_96

theorem c2Chunk_1024_16_four_128 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 128 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_128

theorem c2Chunk_1024_16_four_160 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 160 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_160

theorem c2Chunk_1024_16_four_192 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 192 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_192

theorem c2Chunk_1024_16_four_224 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 224 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_224

theorem c2Chunk_1024_16_four_256 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 256 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_256

theorem c2Chunk_1024_16_four_288 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 288 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_288

theorem c2Chunk_1024_16_four_320 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 320 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_320

theorem c2Chunk_1024_16_four_352 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 352 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_352

theorem c2Chunk_1024_16_four_384 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 384 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_384

theorem c2Chunk_1024_16_four_416 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 416 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_416

theorem c2Chunk_1024_16_four_448 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 448 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_448

theorem c2Chunk_1024_16_four_480 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 480 32 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_480

theorem c2Chunk_1024_16_four_512 :
    packedBinomialRewardUpperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 512 1 c2Grid_1024_16_four = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_four_512

end Paper
