import Paper.FiniteRiskC2_1024_64_pairGrid
import Paper.FiniteRiskPackedBinomialBayes

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2GridFits_1024_64_pair :
    (c2Grid_1024_64_pair.all fun v => decide (v ≤ 10^11)) = true := by
  decide +kernel

theorem c2BayesLower_1024_64_pair :
    (∑ r, (c2PriorWeights_1024_64_pair r : ℤ) * integralWeightedRisk 1024 14735343 10068971 (10^11) c2PriorWeights_1024_64_pair r) * (10^11 : ℕ) ≥
      (592095933 : ℤ) * (∑ r, c2PriorWeights_1024_64_pair r : ℕ) * (((14735343+10068971 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^11 : ℕ))^2) := by
  refine weightedBayesLower_of_packedBinomial c2PriorWeights_1024_64_pair (p := 72) (l := 90)
    (by decide) (by decide) (by decide) (by decide) (by decide) c2GridWitness_1024_64_pair ?_
  decide +kernel


end Paper
