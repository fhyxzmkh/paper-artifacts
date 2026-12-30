import Paper.FiniteRiskC2_1024_16_tripleLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteChunk_1024_16_triple_0 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 0 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_32 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 32 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_64 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 64 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_96 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 96 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_128 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 128 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_triple_160 :
    upperRange 1024 11819159 6987569 72 180 (10^11) (10^11) 321241238 160 32 c2LiteGrid_1024_16_triple = true := by
  decide +kernel

end Paper
