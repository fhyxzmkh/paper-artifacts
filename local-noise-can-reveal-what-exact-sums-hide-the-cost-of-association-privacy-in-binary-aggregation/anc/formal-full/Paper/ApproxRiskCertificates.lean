import Paper.ApproxCertificates
import Paper.ApproxRiskCertificates256
import Paper.ApproxRiskCertificates512

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Paper

open ScalarRisk

theorem approxRiskLower_1024_4_1048576 :
    (2154 / 10^6 : ℝ) ≤ Rn 1048576 (approxOptimalGain 1024 4 (1 / 10^10)) := by
  exact approximateRiskFloor_of_certifiedCeiling (n := 1048576) (T := 1024) (cap := 10187004)
    (ε := 4) (r := 9380065358936 / 10^14) (s := 1024)
    (by decide) (by decide) (by norm_num) privacyCurve_gainCeiling_1024_4
    (by norm_num [gainCeiling]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gainCeiling]) (by norm_num)

theorem approxJointRiskLower_1024_4_1048576 {Q : Channel 1024} {μ : Fin 1024 → ℝ}
    (hCal : Calibrated Q μ) (hPriv : ApproxLDP Q 4 (1 / 10^10)) (hD : D Q 1048576 = 0) :
    (2154 / 10^6 : ℝ) ≤ jointRisk 1048576 Q :=
  approxRiskLower_1024_4_1048576.trans (corollary10_exact_minimax (T := 1024) (n := 1048576)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) hCal hPriv hD)

end Paper
