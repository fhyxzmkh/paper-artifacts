import Paper.FiniteRiskC2_1024_16_tripleLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

c2_lite_nat_literal c2LitePackedSignal_1024_16_triple := priorMass 1024 11819159 6987569 24806 (fun r => c2LitePriorWeights_1024_16_triple r*r.val)

theorem c2LitePackedSignal_1024_16_triple_eq : c2LitePackedSignal_1024_16_triple = priorMass 1024 11819159 6987569 24806 (fun r => c2LitePriorWeights_1024_16_triple r*r.val) := by
  decide +kernel

end Paper
