import Paper.FiniteRiskC2_1024_256_capGrid
import Paper.FiniteRiskPackedBinomialBayes

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2GridFits_1024_256_cap :
    (c2Grid_1024_256_cap.all fun v => decide (v ≤ 10^11)) = true := by
  decide +kernel

theorem c2BayesLower_1024_256_cap :
    (∑ r, (c2PriorWeights_1024_256_cap r : ℤ) * integralWeightedRisk 1024 4697467 3885245 (10^11) c2PriorWeights_1024_256_cap r) * (10^11 : ℕ) ≥
      (2037542793 : ℤ) * (∑ r, c2PriorWeights_1024_256_cap r : ℕ) * (((4697467+3885245 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^11 : ℕ))^2) := by
  refine weightedBayesLower_of_packedBinomial c2PriorWeights_1024_256_cap (p := 72) (l := 90)
    (by decide) (by decide) (by decide) (by decide) (by decide) c2GridWitness_1024_256_cap ?_
  decide +kernel


end Paper
