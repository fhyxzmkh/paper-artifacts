import Paper.FiniteRiskC2_1024_16_fourGrid
import Paper.FiniteRiskC2_1024_16_fourChecksLowerArithmetic

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2BayesLower_1024_16_four :
    (∑ r, (c2PriorWeights_1024_16_four r : ℤ) * integralWeightedRisk 1024 11797741 7015490 (10^11) c2PriorWeights_1024_16_four r) * (10^11 : ℕ) ≥
      (328201477 : ℤ) * (∑ r, c2PriorWeights_1024_16_four r : ℕ) * (((11797741+7015490 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^11 : ℕ))^2) := by
  exact weightedBayesLower_of_packedBinomialReward c2PriorWeights_1024_16_four (p := 72) (l := 180)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    c2GridWitness_1024_16_four c2GridFits_1024_16_four c2BayesLowerArithmetic_1024_16_four

end Paper
