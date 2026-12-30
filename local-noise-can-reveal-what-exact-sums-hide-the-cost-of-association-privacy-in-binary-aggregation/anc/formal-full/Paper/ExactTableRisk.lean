import Paper.ExactTableArithmetic
import Paper.PureRiskCertificates
import Paper.Prop8

set_option autoImplicit false

namespace Paper

open ScalarRisk

theorem exactTable3_D_zero_scalar_lower (i : Fin 5) :
    let r := exactTable3 i
    (r.exactLower : ℝ) ≤ Rn r.users (equalGain 4 r.columns) := by
  let r := exactTable3 i
  let u : ℝ := 4 / (2 * (r.columns : ℝ))
  have hn : 0 < r.users := by fin_cases i <;> decide
  have hT : 0 < r.columns := by fin_cases i <;> decide
  have hu : u < 1 := by fin_cases i <;> norm_num [u, r, exactTable3]
  have hs : 0 < (r.columns : ℝ) := by exact_mod_cast hT
  have hsq : (r.columns : ℝ)^2 = (r.users : ℝ) := by
    exact_mod_cast (exactTable3_dimensions i).2.symm
  have hsample : (r.users : ℝ) * u^2 / (1 - u^2) < 401 / 100 := by
    fin_cases i <;> norm_num [u, r, exactTable3]
  have hprior : (355 / 113 : ℝ)^2 < 10 := by norm_num
  have hR : (267 / 1000 : ℝ)^2 *
      ((r.users : ℝ) * u^2 / (1 - u^2) + (355 / 113 : ℝ)^2) ≤ 1 := by
    have h := add_lt_add hsample hprior
    exact (mul_le_mul_of_nonneg_left h.le (by norm_num : 0 ≤ (267 / 1000 : ℝ)^2)).trans
      (by norm_num)
  have hB : (r.exactLower : ℝ) ≤
      (1 / 4 : ℝ) * (max 0 (267 / 1000 - 1 / (r.columns : ℝ)))^2 := by
    fin_cases i <;> norm_num [r, exactTable3]
  exact pureRiskFloor_of_linearCeiling (n := r.users) (T := r.columns) (ε := 4)
    hn hT (by norm_num) hu (by norm_num) hs hsq hR hB

/-- Every joint decoder for an exact-hiding calibrated pure-LDP channel lies
above the displayed risk lower endpoint in Table 3. -/
theorem exactTable3_D_zero_joint_lower (i : Fin 5) {Q : Channel (exactTable3 i).columns}
    {μ : Fin (exactTable3 i).columns → ℝ} (hCal : Calibrated Q μ) (hPriv : PureLDP Q 4)
    (hD : D Q (exactTable3 i).users = 0) :
    ((exactTable3 i).exactLower : ℝ) ≤ jointRisk (exactTable3 i).users Q := by
  have hT : 0 < (exactTable3 i).columns := by fin_cases i <;> decide
  have hn : 2 ≤ (exactTable3 i).users := by fin_cases i <;> decide
  have hε : 0 < (4 : ℝ) := by norm_num
  have hBest := (proposition8_optimal_equalGain hε hT hn hCal hPriv hD).1
  rw [(equalGainMask_risk hε hT).1] at hBest
  exact (exactTable3_D_zero_scalar_lower i).trans hBest

end Paper
