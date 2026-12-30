import Paper.FiniteRiskC2_1024_16_tripleLiteLiterals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open C2PackedArithmetic

theorem c2LiteBayesLowerArithmetic_1024_16_triple :
    lowerNumerator 1024 11819159 6987569 72 180 (10^11) c2LitePriorWeights_1024_16_triple c2LiteGrid_1024_16_triple * (10^11 : Nat) ≥
      (321234980 : Int) * 2000000000000002 * ((2 : Int)^72)^2 * ((1024 : Int)*(10^11 : Nat))^2 := by
  decide +kernel

end Paper
