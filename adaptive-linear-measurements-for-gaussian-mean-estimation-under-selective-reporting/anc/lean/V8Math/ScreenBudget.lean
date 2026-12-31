import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace V8.RealModel

def screenCorrectionBlocks (n m opening r : ℕ) :=
  min 28 ((m-n-opening)/(r-1))

/-- Both opening and correction use the remaining query budget. -/
theorem screen_query_count {n m opening r : ℕ} (hn : n ≤ m) (hO : opening ≤ m-n) :
    n+opening+screenCorrectionBlocks n m opening r*(r-1) ≤ m := by
  have h₁ := Nat.mul_le_mul_right (r-1) (min_le_right 28 ((m-n-opening)/(r-1)))
  have h₂ := Nat.div_mul_le_self (m-n-opening) (r-1)
  have h := Nat.le_trans h₁ h₂
  unfold screenCorrectionBlocks
  omega

theorem screen_report_count (n m opening r : ℕ) :
    2*n+screenCorrectionBlocks n m opening r*(r-1) ≤ 2*n+28*(r-1) := by
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_right (r-1) (min_le_left ..)

theorem screen_table_report_count {n m opening r : ℕ} (hn : n ≤ 497000) (hr : r ≤ 200) :
    2*n+screenCorrectionBlocks n m opening r*(r-1) ≤ 999572 := by
  apply Nat.le_trans (screen_report_count n m opening r)
  have h := Nat.add_le_add (Nat.mul_le_mul_left 2 hn)
    (Nat.mul_le_mul_left 28 (Nat.sub_le_sub_right hr 1))
  exact h

end V8.RealModel

#print axioms V8.RealModel.screen_query_count
#print axioms V8.RealModel.screen_report_count
#print axioms V8.RealModel.screen_table_report_count
