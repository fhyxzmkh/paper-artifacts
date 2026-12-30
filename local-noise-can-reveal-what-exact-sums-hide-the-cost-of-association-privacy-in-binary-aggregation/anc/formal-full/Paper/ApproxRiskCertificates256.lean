import Paper.ApproxCertificates256
import Paper.RiskFloor

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Paper

open ScalarRisk

theorem approximateRiskFloor_of_certifiedCeiling {n T cap : ℕ} {ε r s B : ℝ}
    (hn : 2 ≤ n) (hT : 0 < T) (hε : 0 < ε)
    (hCurve : (1 / 10^10 : ℝ) < privacyCurve T ε (gainCeiling T cap))
    (hCap : gainCeiling T cap < 1)
    (hr : 0 ≤ r) (hs : 0 < s) (hsq : s^2 = (n : ℝ))
    (hR : r^2 * ((n : ℝ) * (gainCeiling T cap)^2 / (1 - (gainCeiling T cap)^2) +
      (355 / 113 : ℝ)^2) ≤ 1)
    (hB : B ≤ (1 / 4 : ℝ) * (max 0 (r - 1 / s))^2) :
    B ≤ Rn n (approxOptimalGain T ε (1 / 10^10)) := by
  have hu : 0 ≤ gainCeiling T cap := by unfold gainCeiling; positivity
  have hδ : 0 ≤ (1 / 10^10 : ℝ) := by norm_num
  have hδ' : (1 / 10^10 : ℝ) < 1 := by norm_num
  have hLt := approxOptimalGain_lt_of_privacyCurve_gt hε.le hδ ⟨hu, hCap.le⟩ hCurve
  exact hB.trans ((rationalRiskFloor_le_approxScoreBound hu hCap hr hs hsq hR).trans
    (corollary10_score_lower hT hn hε hδ hδ' hLt.le hCap))

theorem approxRiskLower_256_4_65536 :
    (6562 / 10^6 : ℝ) ≤ Rn 65536 (approxOptimalGain 256 4 (1 / 10^10)) := by
  exact approximateRiskFloor_of_certifiedCeiling (n := 65536) (T := 256) (cap := 5142389)
    (ε := 4) (r := 16592067427409 / 10^14) (s := 256)
    (by decide) (by decide) (by norm_num) privacyCurve_gainCeiling_256_4
    (by norm_num [gainCeiling]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gainCeiling]) (by norm_num)

theorem approxRiskLower_256_1_1048576 :
    (6135 / 10^6 : ℝ) ≤ Rn 1048576 (approxOptimalGain 256 1 (1 / 10^10)) := by
  exact approximateRiskFloor_of_certifiedCeiling (n := 1048576) (T := 256) (cap := 1377808)
    (ε := 1) (r := 15763350944019 / 10^14) (s := 1024)
    (by decide) (by decide) (by norm_num) privacyCurve_gainCeiling_256_1
    (by norm_num [gainCeiling]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gainCeiling]) (by norm_num)

theorem approxRiskLower_256_2_1048576 :
    (1965 / 10^6 : ℝ) ≤ Rn 1048576 (approxOptimalGain 256 2 (1 / 10^10)) := by
  exact approximateRiskFloor_of_certifiedCeiling (n := 1048576) (T := 256) (cap := 2675528)
    (ε := 2) (r := 8965191694202 / 10^14) (s := 1024)
    (by decide) (by decide) (by norm_num) privacyCurve_gainCeiling_256_2
    (by norm_num [gainCeiling]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gainCeiling]) (by norm_num)

theorem approxRiskLower_256_4_1048576 :
    (553 / 10^6 : ℝ) ≤ Rn 1048576 (approxOptimalGain 256 4 (1 / 10^10)) := by
  exact approximateRiskFloor_of_certifiedCeiling (n := 1048576) (T := 256) (cap := 5142389)
    (ε := 4) (r := 4804877579452 / 10^14) (s := 1024)
    (by decide) (by decide) (by norm_num) privacyCurve_gainCeiling_256_4
    (by norm_num [gainCeiling]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [gainCeiling]) (by norm_num)

end Paper
