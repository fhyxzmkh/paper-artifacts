import Paper.FiniteRiskIid1024T64Core
import Paper.FiniteRiskIid1024T64Grid

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 65536

namespace Paper

open ScalarRisk

theorem iid1024T64_checked_lower : Iid1024T64Lower := by
  have hStart :
      endpointRiskRow 1024 (10^10) 0 iid1024T64Grid (exactBinomialScan 1024 476351 507073) =
        integralEndpointRisk 1024 507073 476351 (10^10) 0 := by
    rw [iid1024T64Grid_eq, exactBinomialScan_eq _ _ _ (by decide)]
    exact fastEndpointRiskStart_eq _ _ _ _
  have hLast :
      endpointRiskRow 1024 (10^10) 1024 iid1024T64Grid (exactBinomialScan 1024 507073 476351) =
        integralEndpointRisk 1024 507073 476351 (10^10) (Fin.last 1024) := by
    rw [iid1024T64Grid_eq, exactBinomialScan_eq _ _ _ (by decide)]
    exact fastEndpointRiskLast_eq _ _ _ _
  unfold Iid1024T64Lower
  rw [← hStart, ← hLast]
  decide +kernel

end Paper