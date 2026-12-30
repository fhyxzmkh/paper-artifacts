import Paper.FiniteRiskC2_512_16_iidGrid
import Paper.FiniteRiskPackedBinomialBayes

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2GridFits_512_16_iid :
    (c2Grid_512_16_iid.all fun v => decide (v ≤ 10^11)) = true := by
  decide +kernel

theorem c2BayesLower_512_16_iid :
    (∑ r, (c2PriorWeights_512_16_iid r : ℤ) * integralWeightedRisk 512 22401535 17446333 (10^11) c2PriorWeights_512_16_iid r) * (10^11 : ℕ) ≥
      (2293515743 : ℤ) * (∑ r, c2PriorWeights_512_16_iid r : ℕ) * (((22401535+17446333 : ℕ) : ℤ)^512 * ((512 : ℤ)*(10^11 : ℕ))^2) := by
  refine weightedBayesLower_of_packedBinomial c2PriorWeights_512_16_iid (p := 72) (l := 90)
    (by decide) (by decide) (by decide) (by decide) (by decide) c2GridWitness_512_16_iid ?_
  decide +kernel


end Paper
