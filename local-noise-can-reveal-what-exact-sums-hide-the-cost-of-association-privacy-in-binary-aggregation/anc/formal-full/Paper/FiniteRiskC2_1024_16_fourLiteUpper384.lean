import Paper.FiniteRiskC2_1024_16_fourLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteChunk_1024_16_four_384 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 384 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_416 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 416 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_448 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 448 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_480 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 480 32 c2LiteGrid_1024_16_four = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_four_512 :
    upperRange 1024 11797741 7015490 72 180 (10^11) (10^11) 328208920 512 1 c2LiteGrid_1024_16_four = true := by
  decide +kernel

end Paper
