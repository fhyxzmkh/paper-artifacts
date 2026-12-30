import Paper.FiniteRiskIid1024T64Reward

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 65536

namespace Paper

open ScalarRisk

theorem iid1024T64_checked_chunk_192 :
    packedBinomialRewardUpperRange 1024 507073 476351 64 168
      (10^10) (10^9) 112403680 192 64 iid1024T64Grid = true := by
  decide +kernel

theorem iid1024T64_checked_chunk_256 :
    packedBinomialRewardUpperRange 1024 507073 476351 64 168
      (10^10) (10^9) 112403680 256 64 iid1024T64Grid = true := by
  decide +kernel

theorem iid1024T64_checked_chunk_320 :
    packedBinomialRewardUpperRange 1024 507073 476351 64 168
      (10^10) (10^9) 112403680 320 64 iid1024T64Grid = true := by
  decide +kernel

end Paper
