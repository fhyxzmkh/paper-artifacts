import Paper.FiniteRiskC2_1024_16_fourLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

c2_lite_nat_literal c2LitePackedPredictive_1024_16_four := priorMass 1024 11797741 7015490 24807 c2LitePriorWeights_1024_16_four

theorem c2LitePackedPredictive_1024_16_four_eq : c2LitePackedPredictive_1024_16_four = priorMass 1024 11797741 7015490 24807 c2LitePriorWeights_1024_16_four := by
  decide +kernel

end Paper
