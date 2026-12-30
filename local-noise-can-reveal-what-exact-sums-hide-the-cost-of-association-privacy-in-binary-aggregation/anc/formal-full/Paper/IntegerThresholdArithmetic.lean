import Paper.IntegerThresholdTable
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

set_option autoImplicit false

namespace Paper

/-- Number of cube words whose positive-coordinate count is at least the threshold. -/
def thresholdTailCount (T k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico k (T + 1), T.choose j

private theorem sum_telescope_range (f : ℕ → ℝ) (k len : ℕ) :
    (∑ j ∈ Finset.range len, (f (k+j) - f (k+j+1))) = f k - f (k+len) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Finset.sum_range_succ, ih]
    change f k - f (k+len) + (f (k+len) - f (k+len+1)) = f k - f (k+len+1)
    ring

private theorem signedThresholdTail {T k : ℕ} (hk : k ≤ T+1) :
    (∑ j ∈ Finset.Ico k (T+1), (T.choose j : ℝ) * (2*(j : ℝ) - T)) =
      ((k * T.choose k : ℕ) : ℝ) := by
  let f (j : ℕ) := (T.choose j : ℝ) * j
  have hf (j : ℕ) (hj : j ∈ Finset.Ico k (T+1)) :
      (T.choose j : ℝ) * (2*(j : ℝ) - T) = f j - f (j+1) := by
    have hj' : j ≤ T := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
    have h := Nat.choose_succ_right_eq T j
    have h' : (T.choose (j+1) : ℝ) * ((j+1 : ℕ) : ℝ) = (T.choose j : ℝ) * ((T-j : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub hj'] at h'
    unfold f
    push_cast
    nlinarith only [h']
  calc
    _ = ∑ j ∈ Finset.Ico k (T+1), (f j - f (j+1)) := Finset.sum_congr rfl hf
    _ = f k - f (T+1) := by
      rw [Finset.sum_Ico_eq_sum_range, sum_telescope_range, Nat.add_sub_of_le hk]
    _ = _ := by simp [f, mul_comm]

private theorem weightedThresholdSum (T k : ℕ) (R : ℝ) (f : ℕ → ℝ) :
    (∑ j : Fin (T+1), (T.choose j.val : ℝ) * integerThresholdLevelWeight R k j * f j.val) =
      (∑ j ∈ Finset.range (T+1), (T.choose j : ℝ) * f j) +
        (R-1) * (∑ j ∈ Finset.Ico k (T+1), (T.choose j : ℝ) * f j) := by
  have h (j : Fin (T+1)) :
      (T.choose j.val : ℝ) * integerThresholdLevelWeight R k j * f j.val =
        (T.choose j.val : ℝ) * f j.val +
          (R-1) * (if k ≤ j.val then (T.choose j.val : ℝ) * f j.val else 0) := by
    by_cases hj : k ≤ j.val
    · simp only [integerThresholdLevelWeight, ite_eq_left hj]
      ring
    · simp only [integerThresholdLevelWeight, ite_eq_right hj, mul_one, mul_zero, add_zero]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun j => (T.choose j : ℝ) * f j), Fin.sum_univ_eq_sum_range
    (fun j => if k ≤ j then (T.choose j : ℝ) * f j else 0), ← Finset.sum_filter]
  have hf : (Finset.range (T+1)).filter (fun j => k ≤ j) = Finset.Ico k (T+1) := by
    ext j
    simp [and_comm]
  rw [hf]

/-- The signed tail sum telescopes to one boundary binomial coefficient. -/
theorem integerThresholdMeanScore_eq_tail {T k : ℕ} (hk : k ≤ T+1) (R : ℝ) :
    integerThresholdMeanScore T R k =
      (R-1) * ((k * T.choose k : ℕ) : ℝ) /
        (((2^T : ℕ) : ℝ) + (R-1) * (thresholdTailCount T k : ℝ)) := by
  have htotal : (∑ j ∈ Finset.range (T+1), (T.choose j : ℝ)) = ((2^T : ℕ) : ℝ) := by
    exact_mod_cast Nat.sum_range_choose T
  have hcount : (∑ j ∈ Finset.Ico k (T+1), (T.choose j : ℝ)) = (thresholdTailCount T k : ℝ) := by
    unfold thresholdTailCount
    push_cast
    rfl
  have hfull : (∑ j ∈ Finset.range (T+1), (T.choose j : ℝ) * (2*(j : ℝ) - T)) = 0 := by
    simpa [Nat.Ico_zero_eq_range] using signedThresholdTail (show 0 ≤ T+1 by omega)
  have hD : integerThresholdLevelDenom T R k =
      ((2^T : ℕ) : ℝ) + (R-1) * (thresholdTailCount T k : ℝ) := by
    have he := weightedThresholdSum T k R (fun _ => 1)
    simpa [integerThresholdLevelDenom, htotal, hcount] using he
  have hN : integerThresholdLevelNumer T R k = (R-1) * ((k*T.choose k : ℕ) : ℝ) := by
    have he := weightedThresholdSum T k R (fun j => 2 * (j : ℝ) - T)
    simpa [integerThresholdLevelNumer, hfull, signedThresholdTail hk] using he
  rw [integerThresholdMeanScore, hN, hD]

private theorem thresholdTailCount_center (m : ℕ) :
    thresholdTailCount (2*m) (m+1) = (2^(2*m) - (2*m).choose m)/2 := by
  have href : (∑ j ∈ Finset.range m, (2*m).choose j) = thresholdTailCount (2*m) (m+1) := by
    calc
      _ = ∑ j ∈ Finset.range m, (2*m).choose (2*m-j) := Finset.sum_congr rfl fun j hj =>
        (Nat.choose_symm (by have := Finset.mem_range.mp hj; omega)).symm
      _ = _ := by
        unfold thresholdTailCount
        rw [Finset.range_eq_Ico, Finset.sum_Ico_reflect _ _ (by omega)]
        congr
        omega
  have htotal := (Finset.sum_range_add_sum_Ico (fun j => (2*m).choose j)
    (show m+1 ≤ 2*m+1 by omega)).trans (Nat.sum_range_choose (2*m))
  change (∑ j ∈ Finset.range (m+1), (2*m).choose j) +
    thresholdTailCount (2*m) (m+1) = 2^(2*m) at htotal
  rw [Finset.sum_range_succ, href] at htotal
  omega

/-- For an even column count, only the short band above the center is summed. -/
theorem thresholdTailCount_compressed {m k : ℕ} (hlo : m+1 ≤ k) (hhi : k ≤ 2*m+1) :
    thresholdTailCount (2*m) k = (2^(2*m) - (2*m).choose m)/2 -
      ∑ j ∈ Finset.Ico (m+1) k, (2*m).choose j := by
  unfold thresholdTailCount
  have h1 := Finset.sum_range_add_sum_Ico (fun j => (2*m).choose j) hlo
  have h2 := Finset.sum_range_add_sum_Ico (fun j => (2*m).choose j) hhi
  have h3 := Finset.sum_range_add_sum_Ico (fun j => (2*m).choose j)
    (show m+1 ≤ 2*m+1 by omega)
  have hc := thresholdTailCount_center m
  unfold thresholdTailCount at hc
  omega

/-- Exact sum of a short block of adjacent binomial coefficients. -/
def thresholdTailBlock (T : ℕ) : (len i coefficient : ℕ) → ℕ
  | 0, _, _ => 0
  | len+1, i, C => C + thresholdTailBlock T len (i+1) (C * (T-i) / (i+1))

theorem thresholdTailBlock_eq (T k len : ℕ) :
    thresholdTailBlock T len k (T.choose k) = ∑ j ∈ Finset.Ico k (k+len), T.choose j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  induction len generalizing k with
  | zero => simp [thresholdTailBlock]
  | succ len ih =>
    have hCoeff : T.choose k * (T-k) / (k+1) = T.choose (k+1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]
    have hShift : (∑ j ∈ Finset.range len, T.choose (k+1+j)) =
        ∑ j ∈ Finset.range len, T.choose (k+(j+1)) := by
      exact Finset.sum_congr rfl fun j _ => congrArg T.choose (by omega)
    rw [thresholdTailBlock, hCoeff, ih, Finset.sum_range_succ', hShift, Nat.add_zero]
    exact Nat.add_comm _ _

end Paper
