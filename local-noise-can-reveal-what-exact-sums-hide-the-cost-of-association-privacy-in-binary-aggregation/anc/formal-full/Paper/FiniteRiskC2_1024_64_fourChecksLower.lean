import Paper.FiniteRiskC2_1024_64_fourGrid
import Paper.FiniteRiskPackedBinomialBayes

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2GridFits_1024_64_four :
    (c2Grid_1024_64_four.all fun v => decide (v ≤ 10^11)) = true := by
  decide +kernel

theorem c2BayesLower_1024_64_four :
    (∑ r, (c2PriorWeights_1024_64_four r : ℤ) * integralWeightedRisk 1024 3240805 2518023 (10^11) c2PriorWeights_1024_64_four r) * (10^11 : ℕ) ≥
      (1247539669 : ℤ) * (∑ r, c2PriorWeights_1024_64_four r : ℕ) * (((3240805+2518023 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^11 : ℕ))^2) := by
  refine weightedBayesLower_of_packedBinomial c2PriorWeights_1024_64_four (p := 72) (l := 90)
    (by decide) (by decide) (by decide) (by decide) (by decide) c2GridWitness_1024_64_four ?_
  decide +kernel


end Paper
