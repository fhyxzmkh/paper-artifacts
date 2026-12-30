import Paper.FiniteRiskC2_1024_16_iidLiteLower
import Paper.FiniteRiskPackedArithmeticBridge
import Paper.FiniteRiskC2_1024_16_iidGridData
import Paper.FiniteRiskPackedBinomialRewardLower

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk



theorem c2BayesLowerArithmetic_1024_16_iid :
    packedBinomialBayesNumeratorFast 1024 22401535 17446333 72 180 (10^11) c2PriorWeights_1024_16_iid c2Grid_1024_16_iid * (10^11 : ℕ) ≥
      (1268231175 : ℤ) * (∑ r, c2PriorWeights_1024_16_iid r : ℕ) * ((2 : ℤ)^72)^2 * ((1024 : ℤ)*(10^11 : ℕ))^2 := by
  rw [c2PriorWeights_sum_1024_16_iid, ← C2PackedArithmetic.lowerNumerator_eq]
  exact c2LiteBayesLowerArithmetic_1024_16_iid

end Paper
