import Paper.ExactTableArithmetic
import Paper.Table3BinomialTail

set_option autoImplicit false

namespace Paper

noncomputable def exactTable3_residualBound (i : Fin 5) : ℝ :=
  ![193 / 100, 1039 / 5000, 1 / 64, 5 / 65536, 1 / 67108864] i

theorem exactTable3_residualBound_nonneg (i : Fin 5) : 0 ≤ exactTable3_residualBound i := by
  fin_cases i <;> norm_num [exactTable3_residualBound, Matrix.cons_val_zero, Matrix.cons_val_succ]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 10000 in
set_option exponentiation.threshold 2048 in
theorem exactTable3_leakage_arithmetic (i : Fin 5) :
    (((exactTable3 i).users : ℝ)^2) * exactTable3_residualBound i *
      (((2 : ℝ) ^ (((exactTable3 i).users - 1) / 56 : ℕ))⁻¹ +
        (14 / (((exactTable3 i).users - 1 : ℕ) : ℝ))^((exactTable3 i).order + 1)) ≤
      (((2 : ℝ) ^ (exactTable3 i).feedbackBits)⁻¹)^2 := by
  let b := (exactTable3 i).feedbackBits
  let n := (exactTable3 i).users
  let d := exactTable3_residualBound i
  let h := (exactTable3 i).order
  have hb : 2 * b + 64 ≤ (n - 1) / 56 := by
    fin_cases i <;> decide
  have he : ((2 : ℝ) ^ ((n - 1) / 56 : ℕ))⁻¹ ≤ ((2 : ℝ) ^ (2 * b + 64 : ℕ))⁻¹ := by
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hb)
  calc
    _ ≤ ((n : ℝ)^2) * d *
        (((2 : ℝ) ^ (2 * b + 64 : ℕ))⁻¹ + (14 / ((n - 1 : ℕ) : ℝ))^(h + 1)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add he le_rfl)
        (mul_nonneg (sq_nonneg _) (exactTable3_residualBound_nonneg i))
    _ ≤ _ := by
      dsimp only [n, b, d, h]
      fin_cases i <;>
        norm_num [exactTable3,
          exactTable3_residualBound, Matrix.cons_val_zero, Matrix.cons_val_succ]


end Paper
