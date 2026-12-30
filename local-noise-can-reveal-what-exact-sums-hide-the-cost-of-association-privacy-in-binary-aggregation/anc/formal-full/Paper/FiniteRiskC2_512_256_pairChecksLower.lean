import Paper.FiniteRiskC2_512_256_pairGrid
import Paper.FiniteRiskFloorSharedBounds

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2GridFits_512_256_pair :
    (c2Grid_512_256_pair.all fun v => decide (v ≤ 10^11)) = true := by
  decide +kernel

theorem c2BayesLower_512_256_pair :
    (∑ r, (c2PriorWeights_512_256_pair r : ℤ) * integralWeightedRisk 512 12488179 10330305 (10^11) c2PriorWeights_512_256_pair r) * (10^11 : ℕ) ≥
      (3592106773 : ℤ) * (∑ r, c2PriorWeights_512_256_pair r : ℕ) * (((12488179+10330305 : ℕ) : ℤ)^512 * ((512 : ℤ)*(10^11 : ℕ))^2) := by
  refine weightedBayesLower_of_shared c2PriorWeights_512_256_pair (S := 10^22) (width := 160)
    (by decide) (by decide) (by decide) (by decide) c2GridWitness_512_256_pair ?_
  decide +kernel


end Paper
