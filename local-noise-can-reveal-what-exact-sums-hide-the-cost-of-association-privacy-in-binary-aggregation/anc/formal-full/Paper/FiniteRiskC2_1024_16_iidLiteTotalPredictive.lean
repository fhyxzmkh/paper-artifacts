import Paper.FiniteRiskC2_1024_16_iidLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

c2_lite_nat_literal c2LitePackedPredictive_1024_16_iid := priorMass 1024 22401535 17446333 25915 c2LitePriorWeights_1024_16_iid

theorem c2LitePackedPredictive_1024_16_iid_eq : c2LitePackedPredictive_1024_16_iid = priorMass 1024 22401535 17446333 25915 c2LitePriorWeights_1024_16_iid := by
  decide +kernel

end Paper
