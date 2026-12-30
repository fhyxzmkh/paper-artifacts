import Paper.FiniteRiskC2_512_16_fourChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_512_16_four_0 :
    packedBinomialRewardUpperRange 512 11797741 7015490 72 180 (10^11) (10^11) 626041758 0 64 c2Grid_512_16_four = true := by
  decide +kernel

theorem c2Chunk_512_16_four_64 :
    packedBinomialRewardUpperRange 512 11797741 7015490 72 180 (10^11) (10^11) 626041758 64 64 c2Grid_512_16_four = true := by
  decide +kernel

theorem c2Chunk_512_16_four_128 :
    packedBinomialRewardUpperRange 512 11797741 7015490 72 180 (10^11) (10^11) 626041758 128 64 c2Grid_512_16_four = true := by
  decide +kernel

theorem c2Chunk_512_16_four_192 :
    packedBinomialRewardUpperRange 512 11797741 7015490 72 180 (10^11) (10^11) 626041758 192 64 c2Grid_512_16_four = true := by
  decide +kernel

theorem c2Chunk_512_16_four_256 :
    packedBinomialRewardUpperRange 512 11797741 7015490 72 180 (10^11) (10^11) 626041758 256 1 c2Grid_512_16_four = true := by
  decide +kernel

end Paper

