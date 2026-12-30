import Paper.FiniteRiskC2_1024_16_fourLiteTotalPredictive
import Paper.FiniteRiskC2_1024_16_fourLiteTotalSignal

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteGridSlice_1024_16_four_1024 :
    gridSlice 1024 24807 (10^11) 1024 1 c2LitePackedPredictive_1024_16_four c2LitePackedSignal_1024_16_four c2LiteGrid_1024_16_four = true := by
  decide +kernel

end Paper
