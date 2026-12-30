import Paper.FiniteRiskC2_1024_16_tripleGrid
import Paper.FiniteRiskC2_1024_16_tripleChecksLowerArithmetic

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2BayesLower_1024_16_triple :
    (∑ r, (c2PriorWeights_1024_16_triple r : ℤ) * integralWeightedRisk 1024 11819159 6987569 (10^11) c2PriorWeights_1024_16_triple r) * (10^11 : ℕ) ≥
      (321234980 : ℤ) * (∑ r, c2PriorWeights_1024_16_triple r : ℕ) * (((11819159+6987569 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^11 : ℕ))^2) := by
  exact weightedBayesLower_of_packedBinomialReward c2PriorWeights_1024_16_triple (p := 72) (l := 180)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    c2GridWitness_1024_16_triple c2GridFits_1024_16_triple c2BayesLowerArithmetic_1024_16_triple

end Paper
