import Paper.FiniteRiskC2_1024_16_iidGrid
import Paper.FiniteRiskC2_1024_16_iidChecksLowerArithmetic

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2BayesLower_1024_16_iid :
    (∑ r, (c2PriorWeights_1024_16_iid r : ℤ) * integralWeightedRisk 1024 22401535 17446333 (10^11) c2PriorWeights_1024_16_iid r) * (10^11 : ℕ) ≥
      (1268231175 : ℤ) * (∑ r, c2PriorWeights_1024_16_iid r : ℕ) * (((22401535+17446333 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^11 : ℕ))^2) := by
  exact weightedBayesLower_of_packedBinomialReward c2PriorWeights_1024_16_iid (p := 72) (l := 180)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    c2GridWitness_1024_16_iid c2GridFits_1024_16_iid c2BayesLowerArithmetic_1024_16_iid

end Paper
