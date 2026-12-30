import Paper.FiniteRiskC2GapSmall
import Paper.FiniteRiskC2_512_256_pair

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Paper

attribute [local irreducible] frontierRiskGapOfBounds

/-- The tightest gap in the deposited floating-point table is below the stated bound
for the actual order-two channel and the certified posterior rule. -/
theorem c2Risk_512_256_pair_gap :
    frontierRiskGapOfBounds c2Risk_512_256_pair < 113/10^9 :=
  frontierRiskGapOfBounds_lt c2Risk_512_256_pair (by norm_num)

end Paper
