import Paper.FiniteRiskC2_512_16_pairChecksLower
import Paper.FiniteRiskPackedBinomialReward

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_512_16_pair_0 :
    packedBinomialRewardUpperRange 512 25765873 11877849 72 180 (10^11) (10^11) 289876355 0 64 c2Grid_512_16_pair = true := by
  decide +kernel

theorem c2Chunk_512_16_pair_64 :
    packedBinomialRewardUpperRange 512 25765873 11877849 72 180 (10^11) (10^11) 289876355 64 64 c2Grid_512_16_pair = true := by
  decide +kernel

theorem c2Chunk_512_16_pair_128 :
    packedBinomialRewardUpperRange 512 25765873 11877849 72 180 (10^11) (10^11) 289876355 128 64 c2Grid_512_16_pair = true := by
  decide +kernel

theorem c2Chunk_512_16_pair_192 :
    packedBinomialRewardUpperRange 512 25765873 11877849 72 180 (10^11) (10^11) 289876355 192 64 c2Grid_512_16_pair = true := by
  decide +kernel

theorem c2Chunk_512_16_pair_256 :
    packedBinomialRewardUpperRange 512 25765873 11877849 72 180 (10^11) (10^11) 289876355 256 1 c2Grid_512_16_pair = true := by
  decide +kernel

end Paper

