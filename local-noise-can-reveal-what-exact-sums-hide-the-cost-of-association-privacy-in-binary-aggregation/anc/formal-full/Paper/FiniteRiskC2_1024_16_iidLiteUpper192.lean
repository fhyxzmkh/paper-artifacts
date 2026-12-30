import Paper.FiniteRiskC2_1024_16_iidLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteChunk_1024_16_iid_192 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 192 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_224 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 224 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_256 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 256 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_288 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 288 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_320 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 320 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_352 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 352 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

end Paper
