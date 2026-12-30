import Paper.ApproxCertificates512
import Paper.ApproxRiskCertificates256

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Paper

open ScalarRisk

theorem approxRiskLower_512_4_262144 :
    (3901 / 10^6 : ℝ) ≤ Rn 262144 (approxOptimalGain 512 4 (1 / 10^10)) := by
  exact approximateRiskFloor_of_certifiedCeiling (n := 262144) (T := 512) (cap := 7227714)
    (ε := 4) (r := 12687753643775 / 10^14) (s := 512)
    (by decide) (by decide) (by norm_num) privacyCurve_gainCeiling_512_4
    (by norm_num [gainCeiling]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gainCeiling]) (by norm_num)

theorem approxJointRiskLower_512_4_262144 {Q : Channel 512} {μ : Fin 512 → ℝ}
    (hCal : Calibrated Q μ) (hPriv : ApproxLDP Q 4 (1 / 10^10)) (hD : D Q 262144 = 0) :
    (3901 / 10^6 : ℝ) ≤ jointRisk 262144 Q :=
  approxRiskLower_512_4_262144.trans (corollary10_exact_minimax (T := 512) (n := 262144)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) hCal hPriv hD)

end Paper
