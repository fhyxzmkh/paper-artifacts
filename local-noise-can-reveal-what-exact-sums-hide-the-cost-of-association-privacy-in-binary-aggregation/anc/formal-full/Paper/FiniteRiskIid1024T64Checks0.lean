import Paper.FiniteRiskIid1024T64Reward

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 65536

namespace Paper

open ScalarRisk

theorem iid1024T64_checked_chunk_0 :
    packedBinomialRewardUpperRange 1024 507073 476351 64 168
      (10^10) (10^9) 112403680 0 64 iid1024T64Grid = true := by
  decide +kernel

theorem iid1024T64_checked_chunk_64 :
    packedBinomialRewardUpperRange 1024 507073 476351 64 168
      (10^10) (10^9) 112403680 64 64 iid1024T64Grid = true := by
  decide +kernel

theorem iid1024T64_checked_chunk_128 :
    packedBinomialRewardUpperRange 1024 507073 476351 64 168
      (10^10) (10^9) 112403680 128 64 iid1024T64Grid = true := by
  decide +kernel

end Paper
