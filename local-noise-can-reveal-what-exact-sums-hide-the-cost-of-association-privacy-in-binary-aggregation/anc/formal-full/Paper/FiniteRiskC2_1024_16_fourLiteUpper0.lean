import Paper.FiniteRiskC2_1024_16_fourLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteChunk_1024_16_four_0 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 0 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_32 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 32 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_64 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 64 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_96 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 96 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_128 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 128 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_160 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 160 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

end Paper
