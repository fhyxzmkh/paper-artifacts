import Paper.FiniteRiskC2_1024_16_iidLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteChunk_1024_16_iid_384 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 384 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_416 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 416 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_448 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 448 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_480 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 480 32 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

theorem c2LiteChunk_1024_16_iid_512 :
    upperRange 1024 22401535 17446333 72 180 (10^11) (10^11) 1268239741 512 1 c2LiteGrid_1024_16_iid = true := by
  decide +kernel

end Paper
