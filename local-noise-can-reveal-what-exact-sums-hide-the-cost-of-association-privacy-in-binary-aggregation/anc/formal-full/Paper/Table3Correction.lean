import Paper.LayerDegree
import Paper.LayerFeasibility
import Paper.ExactTableArithmetic

open scoped BigOperators

set_option autoImplicit false

namespace Paper

/-- Common scale for the unclipped, clipped, and corrected integer masses. -/
def table3DensityScale (T h : ℕ) : ℕ := 6^h * h.factorial * T^T

def table3RawNumer (T h k : ℕ) : ℕ :=
  7 * (6^h * h.factorial) * (T - 6)^k * (T + 6)^(T-k)

def table3ClipNumer (T h raw : ℕ) : ℕ :=
  max (table3DensityScale T h) (min (49 * table3DensityScale T h) raw)

def table3CorrectionAt : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | (k, w) :: rest, i => if k = i then w else table3CorrectionAt rest i

def table3CorrectedMass (T h : ℕ) (corrections : List (ℕ × ℤ)) (i : ℕ) : ℤ :=
  (T.choose i : ℤ) * (table3ClipNumer T h (table3RawNumer T h i) : ℤ) +
    table3CorrectionAt corrections i

def table3NodeBounds (T h : ℕ) (p : ℕ × ℤ) : Prop :=
  let n := (T.choose p.1 : ℤ)
  let lo := (table3DensityScale T h : ℤ)
  let clipped := (table3ClipNumer T h (table3RawNumer T h p.1) : ℤ)
  n * lo ≤ n * clipped + p.2 ∧ n * clipped + p.2 ≤ n * (49 * lo)

def table3NodeBoundsCheck (T h : ℕ) (corrections : List (ℕ × ℤ)) : Bool :=
  corrections.all fun p =>
    let n := (T.descFactorial p.1 / p.1.factorial : ℕ)
    let mass := (n : ℤ) * (table3ClipNumer T h (table3RawNumer T h p.1) : ℤ) + p.2
    decide ((n : ℤ) * (table3DensityScale T h : ℤ) ≤ mass ∧
      mass ≤ (n : ℤ) * (49 * (table3DensityScale T h : ℤ)))

theorem table3NodeBounds_of_check {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hCheck : table3NodeBoundsCheck T h corrections = true) :
    ∀ p ∈ corrections, table3NodeBounds T h p := by
  simpa [table3NodeBoundsCheck, table3NodeBounds, List.all_eq_true,
    Nat.choose_eq_descFactorial_div_factorial] using hCheck

theorem table3CorrectedMass_bounds {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hNodes : ∀ p ∈ corrections, table3NodeBounds T h p) (i : ℕ) :
    (T.choose i : ℤ) * (table3DensityScale T h : ℤ) ≤ table3CorrectedMass T h corrections i ∧
      table3CorrectedMass T h corrections i ≤ (T.choose i : ℤ) * (49 * (table3DensityScale T h : ℤ)) := by
  induction corrections with
  | nil =>
    simp only [table3CorrectedMass, table3CorrectionAt, add_zero]
    have hlo : table3DensityScale T h ≤ table3ClipNumer T h (table3RawNumer T h i) :=
      le_max_left _ _
    have hup : table3ClipNumer T h (table3RawNumer T h i) ≤ 49 * table3DensityScale T h :=
      max_le (by omega) (min_le_left _ _)
    exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (Int.natCast_nonneg _),
      mul_le_mul_of_nonneg_left (by exact_mod_cast hup) (Int.natCast_nonneg _)⟩
  | cons p rest ih =>
    by_cases hp : p.1 = i
    · have h := hNodes p List.mem_cons_self
      simpa [table3CorrectedMass, table3CorrectionAt, table3NodeBounds, hp] using h
    · have h := ih (fun q hq => hNodes q (List.mem_cons_of_mem _ hq))
      simpa [table3CorrectedMass, table3CorrectionAt, hp] using h

/-- Traverse the integer layers using adjacent-coefficient and adjacent-density
recurrences. The current multiplicity and raw numerator are carried forward. -/
def table3LayerSum (T : ℕ) (f : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | len+1, i, count, raw =>
      f i count raw +
        table3LayerSum T f len (i+1) (count * (T-i) / (i+1)) (raw * (T-6) / (T+6))

private theorem table3RawNumer_step {T h i : ℕ} (hi : i < T) :
    table3RawNumer T h i * (T-6) / (T+6) = table3RawNumer T h (i+1) := by
  have hs : T - i = T - (i+1) + 1 := by omega
  unfold table3RawNumer
  rw [hs, pow_succ (T+6), pow_succ (T-6)]
  have he : 7 * (6^h * h.factorial) * (T-6)^i * ((T+6)^(T-(i+1)) * (T+6)) * (T-6) =
      (7 * (6^h * h.factorial) * ((T-6)^i * (T-6)) * (T+6)^(T-(i+1))) * (T+6) := by ring
  rw [he]
  exact Nat.mul_div_cancel _ (by omega)

theorem table3LayerSum_eq {T h len i : ℕ} (f : ℕ → ℕ → ℕ → ℤ)
    (hi : i + len ≤ T + 1) :
    table3LayerSum T f len i (T.choose i) (table3RawNumer T h i) =
      ∑ j ∈ Finset.range len, f (i+j) (T.choose (i+j)) (table3RawNumer T h (i+j)) := by
  induction len generalizing i with
  | zero => simp [table3LayerSum]
  | succ len ih =>
    rw [table3LayerSum, Finset.sum_range_succ']
    by_cases hl : len = 0
    · subst len
      simp [table3LayerSum]
    · have hc : T.choose i * (T-i) / (i+1) = T.choose (i+1) := by
        rw [← Nat.choose_succ_right_eq]
        exact Nat.mul_div_cancel _ (Nat.succ_pos _)
      rw [hc, table3RawNumer_step (by omega), ih (by omega)]
      have he (j : ℕ) : i + 1 + j = i + (j+1) := by omega
      simp only [Nat.add_zero, he]
      exact add_comm _ _

private def table3Residual (T h : ℕ) (corrections : List (ℕ × ℤ)) (i count raw : ℕ) : ℤ :=
  (count : ℤ) * ((table3ClipNumer T h raw : ℤ) - raw) + table3CorrectionAt corrections i

def table3MomentNumer (T h : ℕ) (corrections : List (ℕ × ℤ)) (j : ℕ) : ℤ :=
  table3LayerSum T (fun i count raw => table3Residual T h corrections i count raw * (i : ℤ)^j)
    (T+1) 0 1 (table3RawNumer T h 0)

def table3MomentCheck (T h : ℕ) (corrections : List (ℕ × ℤ)) : Bool :=
  (List.range (h+1)).all fun j => decide (table3MomentNumer T h corrections j = 0)

theorem table3MomentNumer_eq (T h : ℕ) (corrections : List (ℕ × ℤ)) (j : ℕ) :
    table3MomentNumer T h corrections j =
      ∑ i ∈ Finset.range (T+1),
        (table3CorrectedMass T h corrections i -
          (T.choose i : ℤ) * (table3RawNumer T h i : ℤ)) * (i : ℤ)^j := by
  unfold table3MomentNumer
  have hsum := table3LayerSum_eq (T := T) (h := h) (len := T+1) (i := 0)
    (fun i count raw => table3Residual T h corrections i count raw * (i : ℤ)^j) (by omega)
  simp only [Nat.choose_zero_right, Nat.zero_add] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [table3Residual, table3CorrectedMass]
  ring

theorem table3_powerMoments_of_check {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hCheck : table3MomentCheck T h corrections = true) {j : ℕ} (hj : j ≤ h) :
    (∑ i ∈ Finset.range (T+1), (table3CorrectedMass T h corrections i : ℝ) * (i : ℝ)^j) =
      ∑ i ∈ Finset.range (T+1), (T.choose i : ℝ) * (table3RawNumer T h i : ℝ) * (i : ℝ)^j := by
  have hM : ∀ j, j < h+1 → table3MomentNumer T h corrections j = 0 := by
    simpa [table3MomentCheck, List.all_eq_true] using hCheck
  have hInt := hM j (Nat.lt_succ_of_le hj)
  rw [table3MomentNumer_eq] at hInt
  have h' : (∑ i ∈ Finset.range (T+1),
      ((table3CorrectedMass T h corrections i : ℝ) -
        (T.choose i : ℝ) * (table3RawNumer T h i : ℝ)) * (i : ℝ)^j) = 0 := by
    exact_mod_cast hInt
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h'
  exact h'

end Paper
