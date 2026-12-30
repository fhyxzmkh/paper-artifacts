import Paper.FiniteRiskC2_512_16_iidChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_512_16_iid_0 :
    packedBinomialRewardUpperRange 512 22401535 17446333 72 180 (10^11) (10^11) 2293523617 0 64 c2Grid_512_16_iid = true := by
  decide +kernel

theorem c2Chunk_512_16_iid_64 :
    packedBinomialRewardUpperRange 512 22401535 17446333 72 180 (10^11) (10^11) 2293523617 64 64 c2Grid_512_16_iid = true := by
  decide +kernel

theorem c2Chunk_512_16_iid_128 :
    packedBinomialRewardUpperRange 512 22401535 17446333 72 180 (10^11) (10^11) 2293523617 128 64 c2Grid_512_16_iid = true := by
  decide +kernel

theorem c2Chunk_512_16_iid_192 :
    packedBinomialRewardUpperRange 512 22401535 17446333 72 180 (10^11) (10^11) 2293523617 192 64 c2Grid_512_16_iid = true := by
  decide +kernel

theorem c2Chunk_512_16_iid_256 :
    packedBinomialRewardUpperRange 512 22401535 17446333 72 180 (10^11) (10^11) 2293523617 256 1 c2Grid_512_16_iid = true := by
  decide +kernel

end Paper

