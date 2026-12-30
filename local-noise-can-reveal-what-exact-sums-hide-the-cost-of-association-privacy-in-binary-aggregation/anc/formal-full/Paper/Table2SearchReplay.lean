import Paper.Table2SearchReplayData
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxRecDepth 30000

namespace Paper

/-- The certificate routine stops at its first returned candidate, and the
outer degree loop accepts it only if its squared-leakage bound is at most
the squared target. -/
def Table2DegreeTrial.accepts (trial : Table2DegreeTrial) : Bool :=
  match trial.attempts.findSome? id with
  | none => false
  | some (num, den) => decide (0 < den ∧ 2^80*num ≤ den)

def table2ReplayFirstAccepted (trials : List Table2DegreeTrial) : Option ℕ :=
  (trials.find? Table2DegreeTrial.accepts).map (·.degree)

theorem table2Replay_target_comparison {num den : ℕ} (hden : 0 < den) :
    2^80*num ≤ den ↔ (num : ℚ)/(den : ℚ) ≤ 1/(2^80 : ℚ) := by
  have hd : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have h₂ : (0 : ℚ) < (2 : ℚ)^80 := pow_pos (by norm_num) _
  rw [div_le_div_iff₀ hd h₂,one_mul,mul_comm (num : ℚ) ((2 : ℚ)^80)]
  exact_mod_cast (Iff.rfl : (2^80*num ≤ den) ↔ (2^80*num ≤ den))

/-- The reconstructed six frozen search traces follow the even-order
schedule and select the deposited order at the first passing certificate. -/
theorem table2Replay_firstAccepted (i : Fin 6) :
    (table2ReplayTrials i).map (·.degree) =
        (List.range (table2ReplayDepositedDegree i / 2)).map (fun j => 2*(j+1)) ∧
      table2ReplayFirstAccepted (table2ReplayTrials i) = some (table2ReplayDepositedDegree i) := by
  fin_cases i <;> decide +kernel

end Paper

