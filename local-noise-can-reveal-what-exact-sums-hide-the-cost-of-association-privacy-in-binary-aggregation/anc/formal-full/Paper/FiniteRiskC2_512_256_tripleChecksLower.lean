import Paper.FiniteRiskC2_512_256_tripleGrid
import Paper.FiniteRiskPackedBinomialBayes

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk


theorem c2GridFits_512_256_triple :
    (c2Grid_512_256_triple.all fun v => decide (v ≤ 10^11)) = true := by
  decide +kernel

theorem c2BayesLower_512_256_triple :
    (∑ r, (c2PriorWeights_512_256_triple r : ℤ) * integralWeightedRisk 512 10546897 9303964 (10^11) c2PriorWeights_512_256_triple r) * (10^11 : ℕ) ≥
      (6692792686 : ℤ) * (∑ r, c2PriorWeights_512_256_triple r : ℕ) * (((10546897+9303964 : ℕ) : ℤ)^512 * ((512 : ℤ)*(10^11 : ℕ))^2) := by
  refine weightedBayesLower_of_packedBinomial c2PriorWeights_512_256_triple (p := 72) (l := 90)
    (by decide) (by decide) (by decide) (by decide) (by decide) c2GridWitness_512_256_triple ?_
  decide +kernel


end Paper
