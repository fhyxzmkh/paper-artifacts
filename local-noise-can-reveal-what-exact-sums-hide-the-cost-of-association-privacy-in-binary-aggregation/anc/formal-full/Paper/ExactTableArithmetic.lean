import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

set_option autoImplicit false

namespace Paper

/-- Exact rational display values from the five rows of Table 3. -/
structure ExactTableRow where
  columns : ℕ
  users : ℕ
  order : ℕ
  feedbackBits : ℕ
  maskUpper : ℚ
  exactLower : ℚ

def exactTable3 (i : Fin 5) : ExactTableRow :=
  match i.val with
  | 0 => ⟨128, 16384, 4, 11, 6930 / 1000000, 16794 / 1000000⟩
  | 1 => ⟨256, 65536, 8, 40, 6941 / 1000000, 17304 / 1000000⟩
  | 2 => ⟨512, 262144, 16, 105, 6944 / 1000000, 17562 / 1000000⟩
  | 3 => ⟨1024, 1048576, 32, 254, 6945 / 1000000, 17692 / 1000000⟩
  | _ => ⟨2048, 4194304, 64, 582, 6945 / 1000000, 17757 / 1000000⟩

def exactTableVariance (r : ExactTableRow) : ℚ :=
  ((r.columns : ℚ) ^ 2 - 36) / (144 * (r.users : ℚ))

def exactTableRiskLower (r : ExactTableRow) : ℚ :=
  (267 / 1000 - 1 / (r.columns : ℚ)) ^ 2 / 4

theorem exactTable3_dimensions (i : Fin 5) :
    let r := exactTable3 i
    r.columns = 32 * r.order ∧ r.users = r.columns ^ 2 := by
  fin_cases i <;> decide

theorem exactTable3_outward_risk_arithmetic (i : Fin 5) :
    let r := exactTable3 i
    exactTableVariance r ≤ r.maskUpper ∧ r.exactLower ≤ exactTableRiskLower r ∧
      2 * exactTableVariance r < exactTableRiskLower r := by
  fin_cases i <;> norm_num [exactTable3, exactTableVariance, exactTableRiskLower]

theorem exactTable3_prior_arithmetic (i : Fin 5) :
    let r := exactTable3 i
    4 * (r.columns : ℚ) ^ 2 / ((r.columns : ℚ) ^ 2 - 4) < 401 / 100 ∧
      (1401 / 100 : ℚ) * (267 / 1000) ^ 2 < 1 := by
  fin_cases i <;> norm_num [exactTable3]

theorem exactTable3_likelihood_bound : (49 : ℝ) < Real.exp 4 := by
  have hs := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 9
  have hp : (49 : ℝ) < ∑ j ∈ Finset.range 9, (4 : ℝ) ^ j / j.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hp.trans_le hs

end Paper