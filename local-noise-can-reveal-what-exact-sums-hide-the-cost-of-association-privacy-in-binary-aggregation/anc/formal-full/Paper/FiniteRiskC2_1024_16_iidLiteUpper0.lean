import Paper.FiniteRiskC2_1024_16_iidLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteChunk_1024_16_iid_0 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 0 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_32 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 32 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_64 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 64 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_96 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 96 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_128 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 128 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_160 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 160 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

end Paper
