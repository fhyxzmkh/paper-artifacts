import Paper.FiniteRiskC2_1024_16_tripleLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteChunk_1024_16_triple_384 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 384 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_416 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 416 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_448 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 448 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_480 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 480 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_512 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 512 1 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

end Paper
