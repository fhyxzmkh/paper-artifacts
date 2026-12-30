import Paper.FiniteRiskC2_1024_256_tripleGrid
import Paper.FiniteRiskPackedBinomialBayes

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2GridFits_1024_256_triple :
    (c2Grid_1024_256_triple.all fun v => decide (v ≤ 10^11)) = true := by
  decide +kernel

theorem c2BayesLower_1024_256_triple :
    (∑ r, (c2PriorWeights_1024_256_triple r : ℤ) * integralWeightedRisk 1024 10546897 9303964 (10^11) c2PriorWeights_1024_256_triple r) * (10^11 : ℕ) ≥
      (4007000973 : ℤ) * (∑ r, c2PriorWeights_1024_256_triple r : ℕ) * (((10546897+9303964 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^11 : ℕ))^2) := by
  refine weightedBayesLower_of_packedBinomial c2PriorWeights_1024_256_triple (p := 72) (l := 90)
    (by decide) (by decide) (by decide) (by decide) (by decide) c2GridWitness_1024_256_triple ?_
  decide +kernel


end Paper
