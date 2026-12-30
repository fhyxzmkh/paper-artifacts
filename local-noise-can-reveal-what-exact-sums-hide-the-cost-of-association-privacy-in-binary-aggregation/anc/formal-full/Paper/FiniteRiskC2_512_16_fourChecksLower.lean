import Paper.FiniteRiskC2_512_16_fourGrid
import Paper.FiniteRiskPackedBinomialBayes

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2GridFits_512_16_four :
    (c2Grid_512_16_four.all fun v => decide (v ≤ 10^11)) = true := by
  decide +kernel

theorem c2BayesLower_512_16_four :
    (∑ r, (c2PriorWeights_512_16_four r : ℤ) * integralWeightedRisk 512 11797741 7015490 (10^11) c2PriorWeights_512_16_four r) * (10^11 : ℕ) ≥
      (626034120 : ℤ) * (∑ r, c2PriorWeights_512_16_four r : ℕ) * (((11797741+7015490 : ℕ) : ℤ)^512 * ((512 : ℤ)*(10^11 : ℕ))^2) := by
  refine weightedBayesLower_of_packedBinomial c2PriorWeights_512_16_four (p := 72) (l := 90)
    (by decide) (by decide) (by decide) (by decide) (by decide) c2GridWitness_512_16_four ?_
  decide +kernel


end Paper
