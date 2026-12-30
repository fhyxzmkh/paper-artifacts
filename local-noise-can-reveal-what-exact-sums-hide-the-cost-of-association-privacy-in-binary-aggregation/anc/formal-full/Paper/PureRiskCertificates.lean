import Paper.RiskFloor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

namespace Paper

open ScalarRisk

theorem equalGain_le_linear {T : ℕ} {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    equalGain ε T ≤ ε / (2 * (T : ℝ)) := by
  have he := equalGain_bounds hε hT
  have h := Real.sum_range_le_artanh he.1.le he.2 1
  simpa [equalGain, Real.artanh_tanh] using h

/-- Pure LDP needs only the simpler linear ceiling on the hyperbolic-tangent
gain for the precision displayed in Table 2. -/
theorem pureRiskFloor_of_linearCeiling {n T : ℕ} {ε r s B : ℝ}
    (hn : 0 < n) (hT : 0 < T) (hε : 0 < ε)
    (hCap : ε / (2 * (T : ℝ)) < 1)
    (hr : 0 ≤ r) (hs : 0 < s) (hsq : s^2 = (n : ℝ))
    (hR : r^2 * ((n : ℝ) * (ε / (2 * (T : ℝ)))^2 / (1 - (ε / (2 * (T : ℝ)))^2) +
      (355 / 113 : ℝ)^2) ≤ 1)
    (hB : B ≤ (1 / 4 : ℝ) * (max 0 (r - 1 / s))^2) :
    B ≤ Rn n (equalGain ε T) := by
  have hu : 0 ≤ ε / (2 * (T : ℝ)) := by positivity
  have he := equalGain_bounds hε hT
  exact hB.trans ((rationalRiskFloor_le_approxScoreBound hu hCap hr hs hsq hR).trans
    ((scalarRisk_ge_approxScoreBound hn hu hCap).trans
      (Rn_monotone he.1.le (equalGain_le_linear hε hT) hCap.le)))

theorem pureRiskLower_256_4_65536 :
    (1750 / 10^5 : ℝ) ≤ Rn 65536 (equalGain 4 256) := by
  exact pureRiskFloor_of_linearCeiling (n := 65536) (T := 256) (ε := 4)
    (r := 26851225646238 / 10^14) (s := 256)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem pureRiskLower_512_4_262144 :
    (1776 / 10^5 : ℝ) ≤ Rn 262144 (equalGain 4 512) := by
  exact pureRiskFloor_of_linearCeiling (n := 262144) (T := 512) (ε := 4)
    (r := 26851402902300 / 10^14) (s := 512)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem pureRiskLower_1024_4_1048576 :
    (1789 / 10^5 : ℝ) ≤ Rn 1048576 (equalGain 4 1024) := by
  exact pureRiskFloor_of_linearCeiling (n := 1048576) (T := 1024) (ε := 4)
    (r := 26851447214329 / 10^14) (s := 1024)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem pureRiskLower_256_1_1048576 :
    (1789 / 10^5 : ℝ) ≤ Rn 1048576 (equalGain 1 256) := by
  exact pureRiskFloor_of_linearCeiling (n := 1048576) (T := 256) (ε := 1)
    (r := 26851447214329 / 10^14) (s := 1024)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem pureRiskLower_256_2_1048576 :
    (956 / 10^5 : ℝ) ≤ Rn 1048576 (equalGain 2 256) := by
  exact pureRiskFloor_of_linearCeiling (n := 1048576) (T := 256) (ε := 2)
    (r := 19660884090896 / 10^14) (s := 1024)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem pureRiskLower_256_4_1048576 :
    (332 / 10^5 : ℝ) ≤ Rn 1048576 (equalGain 4 256) := by
  exact pureRiskFloor_of_linearCeiling (n := 1048576) (T := 256) (ε := 4)
    (r := 11634711673258 / 10^14) (s := 1024)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Paper
