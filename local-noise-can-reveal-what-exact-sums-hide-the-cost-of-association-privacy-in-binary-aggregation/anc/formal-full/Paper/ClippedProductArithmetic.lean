import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

open scoped BigOperators

set_option autoImplicit false

namespace Paper

def clipRawNumerator (T a b i : ℕ) : ℕ :=
  a^i * b^(T-i)

def clipInteger (A B u : ℕ) : ℕ :=
  max A (min B u)

def clipIntegerError (A B u : ℕ) : ℕ :=
  (u - clipInteger A B u) + (clipInteger A B u - u)

def clippedRawL1Numerator (T a b A B : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (T+1), T.choose i * clipIntegerError A B (clipRawNumerator T a b i)

private theorem clipRaw_shift {T a b i : ℕ} (hi : i < T) :
    clipRawNumerator T a b i * a = clipRawNumerator T a b (i+1) * b := by
  have hs : T-i = T-(i+1)+1 := by omega
  unfold clipRawNumerator
  rw [hs, pow_succ b, pow_succ a]
  ring

theorem clipRawNumerator_antitone {T a b i j : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (hij : i ≤ j) (hj : j ≤ T) : clipRawNumerator T a b j ≤ clipRawNumerator T a b i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases h : i ≤ j
    · have ih' := ih h (by omega)
      have hs : clipRawNumerator T a b (j+1) ≤ clipRawNumerator T a b j := by
        apply (Nat.le_of_mul_le_mul_right ?_ hb)
        rw [← clipRaw_shift (show j < T by omega)]
        exact Nat.mul_le_mul_left _ hab
      exact hs.trans ih'
    · have hi : i = j+1 := by omega
      simp [hi]

def clipErrorBand (T a b A B : ℕ) : (len i count raw : ℕ) → ℕ
  | 0, _, _, _ => 0
  | len+1, i, count, raw => count * clipIntegerError A B raw +
      clipErrorBand T a b A B len (i+1) (count*(T-i)/(i+1)) (raw*a/b)

theorem clipErrorBand_eq {T a b A B i len : ℕ} (hb : 0 < b) (hi : i+len ≤ T+1) :
    clipErrorBand T a b A B len i (T.choose i) (clipRawNumerator T a b i) =
      ∑ j ∈ Finset.Ico i (i+len), T.choose j * clipIntegerError A B (clipRawNumerator T a b j) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  induction len generalizing i with
  | zero => simp [clipErrorBand]
  | succ len ih =>
    by_cases hn : len = 0
    · subst len
      simp [clipErrorBand]
    · have hc : T.choose i * (T-i) / (i+1) = T.choose (i+1) := by
        rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]
      have hraw : clipRawNumerator T a b i * a / b = clipRawNumerator T a b (i+1) := by
        rw [clipRaw_shift (show i < T by omega), Nat.mul_div_cancel _ hb]
      let f (k : ℕ) := T.choose k * clipIntegerError A B (clipRawNumerator T a b k)
      have hShift : (∑ j ∈ Finset.range len, f (i+1+j)) =
          ∑ j ∈ Finset.range len, f (i+(j+1)) := by
        exact Finset.sum_congr rfl fun j _ => congrArg f (by omega)
      rw [clipErrorBand, hc, hraw, ih (by omega), Finset.sum_range_succ', Nat.add_zero]
      change f i + (∑ j ∈ Finset.range len, f (i+1+j)) =
        (∑ j ∈ Finset.range len, f (i+(j+1))) + f i
      rw [hShift, Nat.add_comm (f i)]

private theorem growingPrefix_bound (f : ℕ → ℕ) (j : ℕ)
    (h : ∀ i < j, 4*f i ≤ 3*f (i+1)) :
    (∑ i ∈ Finset.range j, f i) ≤ 3*f j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h j (by omega)
    rw [Finset.sum_range_succ]
    omega

private theorem decreasingSuffix_bound (f : ℕ → ℕ) {j len : ℕ}
    (h : ∀ i, j ≤ i → i < j+len → 4*f (i+1) ≤ 3*f i) :
    (∑ i ∈ Finset.Ico j (j+len), f i) ≤ 4*f j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  induction len generalizing j with
  | zero => simp
  | succ len ih =>
    have ih' := ih (j := j+1) (fun i hL hU => h i (by omega) (by omega))
    have hstep := h j le_rfl (by omega)
    have hShift : (∑ i ∈ Finset.range len, f (j+(i+1))) =
        ∑ i ∈ Finset.range len, f (j+1+i) := by
      exact Finset.sum_congr rfl fun i _ => congrArg f (by omega)
    rw [Finset.sum_range_succ', Nat.add_zero, hShift]
    omega

private theorem rawBinomial_growth {T a b i : ℕ} (hb : 0 < b) (hi : i < T)
    (hr : 4*(i+1)*b ≤ 3*(T-i)*a) :
    4*(T.choose i * clipRawNumerator T a b i) ≤
      3*(T.choose (i+1) * clipRawNumerator T a b (i+1)) := by
  let F (j : ℕ) := T.choose j * clipRawNumerator T a b j
  have he : F i * (T-i) * a = F (i+1) * (i+1) * b := by
    calc
      _ = (T.choose i * (T-i)) * (clipRawNumerator T a b i * a) := by unfold F; ring
      _ = (T.choose (i+1) * (i+1)) * (clipRawNumerator T a b (i+1) * b) := by
        rw [← Nat.choose_succ_right_eq, clipRaw_shift hi]
      _ = _ := by unfold F; ring
  change 4*F i ≤ 3*F (i+1)
  apply Nat.le_of_mul_le_mul_right (c := (i+1)*b) _ (by positivity)
  calc
    _ = F i * (4*(i+1)*b) := by ring
    _ ≤ F i * (3*(T-i)*a) := Nat.mul_le_mul_left _ hr
    _ = 3 * (F i * (T-i) * a) := by ring
    _ = _ := by rw [he]; ring

private theorem binomial_decay {T i : ℕ} (hr : 4*(T-i) ≤ 3*(i+1)) :
    4*T.choose (i+1) ≤ 3*T.choose i := by
  apply Nat.le_of_mul_le_mul_right (c := i+1) _ (by omega)
  calc
    _ = 4 * (T.choose (i+1)*(i+1)) := by ring
    _ = T.choose i * (4*(T-i)) := by rw [Nat.choose_succ_right_eq]; ring
    _ ≤ T.choose i * (3*(i+1)) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

private theorem clipIntegerError_le_raw {A B u : ℕ} (h : A ≤ u) :
    clipIntegerError A B u ≤ u := by
  have hc : clipInteger A B u ≤ u := max_le h (min_le_right _ _)
  unfold clipIntegerError
  rw [Nat.sub_eq_zero_of_le hc, add_zero]
  exact Nat.sub_le _ _

private theorem clipIntegerError_le_lower {A B u : ℕ} (h : u ≤ B) :
    clipIntegerError A B u ≤ A := by
  unfold clipIntegerError clipInteger
  rw [min_eq_right h, Nat.sub_eq_zero_of_le (le_max_right _ _), zero_add]
  by_cases hu : A ≤ u
  · simp [max_eq_right hu]
  · rw [max_eq_left (by omega : u ≤ A)]
    exact Nat.sub_le _ _

/-- The interior contributes zero. Only a short interval on each clipped tail
is evaluated exactly; the remaining two tails are bounded geometrically. -/
theorem clippedRawL1Numerator_le_compressed
    {T a b A B j m₁ m₂ ell : ℕ}
    (hab : a ≤ b) (hb : 0 < b)
    (hj : j ≤ m₁) (hm : m₁ < m₂) (hell : m₂ ≤ ell) (hT : ell ≤ T+1)
    (hu : clipRawNumerator T a b m₁ ≤ B)
    (hl : A ≤ clipRawNumerator T a b (m₂-1))
    (hgrow : 4*(j+1)*b ≤ 3*(T-j)*a)
    (hdecay : 4*(T-ell) ≤ 3*(ell+1)) :
    clippedRawL1Numerator T a b A B ≤
      3*(T.choose j * clipRawNumerator T a b j) +
      clipErrorBand T a b A B (m₁-j) j (T.choose j) (clipRawNumerator T a b j) +
      clipErrorBand T a b A B (ell-m₂) m₂ (T.choose m₂) (clipRawNumerator T a b m₂) +
      4*(T.choose ell*A) := by
  let D (i : ℕ) := T.choose i * clipIntegerError A B (clipRawNumerator T a b i)
  let F (i : ℕ) := T.choose i * clipRawNumerator T a b i
  let G (i : ℕ) := T.choose i * A
  have hL (i : ℕ) (hi : i < m₂) : A ≤ clipRawNumerator T a b i :=
    hl.trans (clipRawNumerator_antitone hab hb (by omega) (by omega))
  have hU (i : ℕ) (hi : m₁ ≤ i) (hi' : i ≤ T) : clipRawNumerator T a b i ≤ B :=
    (clipRawNumerator_antitone hab hb hi hi').trans hu
  have hprefix : ∑ i ∈ Finset.range j, D i ≤ 3*F j := by
    refine (Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _
      (clipIntegerError_le_raw (hL i (by have := Finset.mem_range.mp hi; omega)))).trans ?_
    apply growingPrefix_bound
    intro i hi
    apply rawBinomial_growth hb (by omega)
    calc
      _ ≤ 4*(j+1)*b := by gcongr
      _ ≤ 3*(T-j)*a := hgrow
      _ ≤ _ := by gcongr
  have hmiddle : ∑ i ∈ Finset.Ico m₁ m₂, D i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
    unfold D clipIntegerError clipInteger
    rw [min_eq_right (hU i hi₁ (by omega)), max_eq_right (hL i hi₂)]
    simp
  have hsuffix : ∑ i ∈ Finset.Ico ell (T+1), D i ≤ 4*G ell := by
    refine (Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _
      (clipIntegerError_le_lower (hU i (by have := (Finset.mem_Ico.mp hi).1; omega)
        (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2)))).trans ?_
    rw [show T.succ = ell + (T+1-ell) by omega]
    apply decreasingSuffix_bound
    intro i hi _
    have hr : 4*(T-i) ≤ 3*(i+1) := by
      calc
        _ ≤ 4*(T-ell) := by gcongr
        _ ≤ 3*(ell+1) := hdecay
        _ ≤ _ := by gcongr
    have h := Nat.mul_le_mul_right A (binomial_decay hr)
    simpa only [G, Nat.mul_assoc] using h
  have hband₁ := clipErrorBand_eq (T := T) (a := a) (b := b) (A := A) (B := B)
    (i := j) (len := m₁-j) hb (by omega)
  have hband₂ := clipErrorBand_eq (T := T) (a := a) (b := b) (A := A) (B := B)
    (i := m₂) (len := ell-m₂) hb (by omega)
  rw [Nat.add_sub_of_le hj] at hband₁
  rw [Nat.add_sub_of_le hell] at hband₂
  change _ = ∑ i ∈ Finset.Ico j m₁, D i at hband₁
  change _ = ∑ i ∈ Finset.Ico m₂ ell, D i at hband₂
  rw [hband₁, hband₂]
  change (∑ i ∈ Finset.range (T+1), D i) ≤ _ + _ + _ + _
  have h1 := Finset.sum_range_add_sum_Ico D hj
  have h2 := Finset.sum_range_add_sum_Ico D hm.le
  have h3 := Finset.sum_range_add_sum_Ico D hell
  have h4 := Finset.sum_range_add_sum_Ico D hT
  change _ ≤ 3*F j + _ + _ + 4*G ell
  omega

end Paper
