import Paper.FiniteRiskC2_1024_16_fourLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteChunk_1024_16_four_192 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 192 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_224 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 224 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_256 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 256 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_288 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 288 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_320 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 320 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_352 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 352 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

end Paper
