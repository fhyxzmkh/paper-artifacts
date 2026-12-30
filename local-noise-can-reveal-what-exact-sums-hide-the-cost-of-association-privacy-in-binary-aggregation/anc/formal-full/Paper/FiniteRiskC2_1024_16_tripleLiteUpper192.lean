import Paper.FiniteRiskC2_1024_16_tripleLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteChunk_1024_16_triple_192 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 192 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_224 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 224 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_256 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 256 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_288 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 288 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_320 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 320 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_352 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 352 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

end Paper
