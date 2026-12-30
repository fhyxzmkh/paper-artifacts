import Paper.FiniteRiskC2_1024_16_iidLiteTotalPredictive
import Paper.FiniteRiskC2_1024_16_iidLiteTotalSignal

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteGridSlice_1024_16_iid_512 :
    gridSlice 1024 25915 (10^11) 512 128 c2LitePackedPredictive_1024_16_iid c2LitePackedSignal_1024_16_iid c2LiteGrid_1024_16_iid = true := by
  decide +kernel

end Paper
