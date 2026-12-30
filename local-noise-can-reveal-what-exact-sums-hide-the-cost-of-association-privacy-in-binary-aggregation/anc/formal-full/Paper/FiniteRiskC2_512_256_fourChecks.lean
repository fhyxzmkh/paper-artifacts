import Paper.FiniteRiskC2_512_256_fourChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_512_256_four_0 :
    packedBinomialRewardUpperRange 512 10492723 9256441 72 180 (10^11) (10^11) 6695004766 0 64 c2Grid_512_256_four = true := by
  decide +kernel

theorem c2Chunk_512_256_four_64 :
    packedBinomialRewardUpperRange 512 10492723 9256441 72 180 (10^11) (10^11) 6695004766 64 64 c2Grid_512_256_four = true := by
  decide +kernel

theorem c2Chunk_512_256_four_128 :
    packedBinomialRewardUpperRange 512 10492723 9256441 72 180 (10^11) (10^11) 6695004766 128 64 c2Grid_512_256_four = true := by
  decide +kernel

theorem c2Chunk_512_256_four_192 :
    packedBinomialRewardUpperRange 512 10492723 9256441 72 180 (10^11) (10^11) 6695004766 192 64 c2Grid_512_256_four = true := by
  decide +kernel

theorem c2Chunk_512_256_four_256 :
    packedBinomialRewardUpperRange 512 10492723 9256441 72 180 (10^11) (10^11) 6695004766 256 1 c2Grid_512_256_four = true := by
  decide +kernel

end Paper

