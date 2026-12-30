import Paper.FiniteRiskC2_1024_16_iidLiteUpper0
import Paper.FiniteRiskC2_1024_16_iidLiteUpper192
import Paper.FiniteRiskC2_1024_16_iidLiteUpper384
import Paper.FiniteRiskPackedArithmeticBridge
import Paper.FiniteRiskC2_1024_16_iidGridData
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_1024_16_iid_0 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 0 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_0

theorem c2Chunk_1024_16_iid_32 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 32 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_32

theorem c2Chunk_1024_16_iid_64 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 64 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_64

theorem c2Chunk_1024_16_iid_96 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 96 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_96

theorem c2Chunk_1024_16_iid_128 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 128 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_128

theorem c2Chunk_1024_16_iid_160 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 160 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_160

theorem c2Chunk_1024_16_iid_192 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 192 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_192

theorem c2Chunk_1024_16_iid_224 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 224 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_224

theorem c2Chunk_1024_16_iid_256 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 256 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_256

theorem c2Chunk_1024_16_iid_288 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 288 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_288

theorem c2Chunk_1024_16_iid_320 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 320 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_320

theorem c2Chunk_1024_16_iid_352 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 352 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_352

theorem c2Chunk_1024_16_iid_384 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 384 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_384

theorem c2Chunk_1024_16_iid_416 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 416 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_416

theorem c2Chunk_1024_16_iid_448 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 448 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_448

theorem c2Chunk_1024_16_iid_480 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 480 32 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_480

theorem c2Chunk_1024_16_iid_512 :
    packedBinomialRewardUpperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 512 1 c2Grid_1024_16_iid = true := by
  rw [← C2PackedArithmetic.upperRange_eq]
  exact c2LiteChunk_1024_16_iid_512

end Paper
