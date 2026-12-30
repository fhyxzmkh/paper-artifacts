import Paper.FiniteRiskC2_1024_16_tripleLiteLower
import Paper.FiniteRiskPackedArithmeticBridge
import Paper.FiniteRiskC2_1024_16_tripleGridData
import Paper.FiniteRiskPackedBinomialRewardLower

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk



theorem c2BayesLowerArithmetic_1024_16_triple :
    packedBinomialBayesNumeratorFast 1024 11819159 6987569 72 180 (10^11) c2PriorWeights_1024_16_triple c2Grid_1024_16_triple * (10^11 : ℕ) ≥
      (321234980 : ℤ) * (∑ r, c2PriorWeights_1024_16_triple r : ℕ) * ((2 : ℤ)^72)^2 * ((1024 : ℤ)*(10^11 : ℕ))^2 := by
  rw [c2PriorWeights_sum_1024_16_triple, ← C2PackedArithmetic.lowerNumerator_eq]
  exact c2LiteBayesLowerArithmetic_1024_16_triple

end Paper
