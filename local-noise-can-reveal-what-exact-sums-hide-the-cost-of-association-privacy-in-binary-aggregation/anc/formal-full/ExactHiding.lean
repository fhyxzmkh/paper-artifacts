import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactHiding

/-- Two Bernoulli marginals that change with their own input bits. The
four equations compare pairs of rows at the four possible output patterns.
The signs of the residuals alternate because proper marginals factor. -/
theorem rectangle (p q w a b c d : ℝ) (hw : w ≠ 0)
    (hp : p ≠ 1-p) (hq : q ≠ 1-q)
    (e : (w*p*q+a)*(w*(1-p)*(1-q)+d) =
         (w*p*(1-q)+b)*(w*(1-p)*q+c))
    (f : (w*(1-p)*q-a)*(w*p*(1-q)-d) =
         (w*(1-p)*(1-q)-b)*(w*p*q-c))
    (g : (w*p*(1-q)-a)*(w*(1-p)*q-d) =
         (w*p*q-b)*(w*(1-p)*(1-q)-c))
    (h : (w*(1-p)*(1-q)+a)*(w*p*q+d) =
         (w*(1-p)*q+b)*(w*p*(1-q)+c)) : a = 0 := by
  have hp' : 1-2*p ≠ 0 := by intro k; apply hp; linarith
  have hq' : 1-2*q ≠ 0 := by intro k; apply hq; linarith
  have t : a-b-c+d = 0 := by
    apply (mul_eq_zero.mp (show w*(a-b-c+d) = 0 by
      linear_combination e - f - g + h)).resolve_left hw
  have u : a-b = 0 := by
    apply (mul_eq_zero.mp (show w*(1-2*p)*(a-b) = 0 by
      linear_combination e - g - w*p*t)).resolve_left (mul_ne_zero hw hp')
  have v : a-c = 0 := by
    apply (mul_eq_zero.mp (show w*(1-2*q)*(a-c) = 0 by
      linear_combination e - f - w*q*t)).resolve_left (mul_ne_zero hw hq')
  have hb : b = a := by linarith
  have hc : c = a := by linarith
  have hd : d = a := by linarith
  subst b; subst c; subst d
  apply (mul_eq_zero.mp (show w*(1-2*p)*(1-2*q)*a = 0 by
    linear_combination e)).resolve_left (mul_ne_zero (mul_ne_zero hw hp') hq')

variable {I : Type} [DecidableEq I]
abbrev Row (I : Type) := I → Bool

def flip (i : I) (x : Row I) : Row I := fun k => if k = i then !(x k) else x k

def bit (r : I → ℝ) (x y : Row I) (k : I) : ℝ :=
  if x k = y k then r k else 1 - r k

variable (r : I → ℝ) (P : Row I → Finset I → Row I → ℝ)

def independent (s : Finset I) (x y : Row I) := ∏ k ∈ s, bit r x y k

def err (s : Finset I) (x y : Row I) := P x s y - independent r s x y

lemma bit_out (i : I) (x y : Row I) :
    bit r x (flip i y) i = 1 - bit r x y i := by
  simp only [bit, flip, ite_true]
  cases x i <;> cases y i <;> simp

lemma bit_in (i : I) (x y : Row I) :
    bit r (flip i x) y i = 1 - bit r x y i := by
  simp only [bit, flip, ite_true]
  cases x i <;> cases y i <;> simp

lemma bit_other (x y : Row I) {i k : I} (h : k ≠ i) :
    bit r x (flip i y) k = bit r x y k ∧ bit r (flip i x) y k = bit r x y k := by
  simp [bit, flip, h]

/-- The residual changes sign if the marginal deleting i factors. -/
lemma alternate (split : ∀ x s y i, i ∈ s →
      P x s y + P x s (flip i y) = P x (s.erase i) y)
    {s : Finset I} {i : I} (hi : i ∈ s)
    (ih : ∀ x y, P x (s.erase i) y = independent r (s.erase i) x y)
    (x y : Row I) : err r P s x (flip i y) = - err r P s x y := by
  have a := split x s y i hi
  rw [ih] at a
  have tail : independent r (s.erase i) x (flip i y) = independent r (s.erase i) x y :=
    Finset.prod_congr rfl fun k hk => (bit_other r x y (Finset.mem_erase.mp hk).1).1
  have peel : ∀ z, independent r s x z = bit r x z i * independent r (s.erase i) x z := by
    intro z
    unfold independent
    rw [← Finset.prod_insert (Finset.notMem_erase i s), Finset.insert_erase hi]
  unfold err
  rw [peel, peel y, tail, bit_out]
  linear_combination a

/-- Extreme column events for a pair of rows that differ in two bits. -/
def Rectangles : Prop :=
  ∀ (s : Finset I) (x y : Row I) (i j : I), i ≠ j →
    P x s y * P (flip i (flip j x)) s y = P (flip j x) s y * P (flip i x) s y

lemma fourRows (rect : Rectangles P) (s : Finset I) (x y : Row I) (i j : I)
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    let w := independent r ((s.erase i).erase j) x y
    let p := bit r x y i
    let q := bit r x y j
    let d := fun z => err r P s z y
    (w*p*q+d x)*(w*(1-p)*(1-q)+d (flip i (flip j x))) =
    (w*p*(1-q)+d (flip j x))*(w*(1-p)*q+d (flip i x)) := by
  let u := (s.erase i).erase j
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have row (z : Row I) :
      P z s y = independent r u z y * bit r z y i * bit r z y j + err r P s z y := by
    have peel : independent r s z y = bit r z y i * (bit r z y j * independent r u z y) := by
      unfold independent
      dsimp [u]
      rw [← Finset.prod_insert (Finset.notMem_erase j (s.erase i)), Finset.insert_erase hj',
          ← Finset.prod_insert (Finset.notMem_erase i s), Finset.insert_erase hi]
    unfold err
    rw [peel]
    ring
  have ti (z : Row I) : independent r u (flip i z) y = independent r u z y :=
    Finset.prod_congr rfl fun k hk =>
      (bit_other r z y (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1).2
  have tj : independent r u (flip j x) y = independent r u x y :=
    Finset.prod_congr rfl fun k hk => (bit_other r x y (Finset.mem_erase.mp hk).1).2
  have h := rect s x y i j hij
  rw [row x, row (flip i (flip j x)), row (flip j x), row (flip i x),
    ti, ti, tj, bit_in, (bit_other r x y hij).2,
    (bit_other r (flip j x) y (Ne.symm hij)).2, bit_in,
    (bit_other r x y (Ne.symm hij)).2, bit_in] at h
  exact h

/-- Every finite cylinder probability is the product of its calibrated marginals. -/
theorem factor (nondeg : ∀ k, 0 < r k ∧ r k < 1 ∧ r k ≠ 1 - r k)
    (empty : ∀ x y, P x ∅ y = 1)
    (single : ∀ x y i, P x {i} y = bit r x y i)
    (split : ∀ x s y i, i ∈ s → P x s y + P x s (flip i y) = P x (s.erase i) y)
    (rect : Rectangles P) (s : Finset I) :
    ∀ x y, P x s y = independent r s x y := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro x y
    by_cases hs : s = ∅
    · simp [hs, empty, independent]
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
    by_cases hs' : s.erase i = ∅
    · have he := Finset.insert_erase hi
      rw [hs'] at he
      rw [← he]
      simp [independent, single]
    obtain ⟨j,hj'⟩ := Finset.ne_empty_iff_nonempty.mp hs'
    obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj'
    have hij := Ne.symm hji
    have ai := alternate r P split hi (ih _ (Finset.erase_ssubset hi))
    have aj := alternate r P split hj (ih _ (Finset.erase_ssubset hj))
    let u := (s.erase i).erase j
    have wi (z : Row I) : independent r u x (flip i z) = independent r u x z :=
      Finset.prod_congr rfl fun k hk =>
        (bit_other r x z (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1).1
    have wj : independent r u x (flip j y) = independent r u x y :=
      Finset.prod_congr rfl fun k hk => (bit_other r x y (Finset.mem_erase.mp hk).1).1
    have hw : independent r u x y ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k _
      obtain ⟨h0,h1,_⟩ := nondeg k
      unfold bit
      split <;> linarith
    have hn (k : I) : bit r x y k ≠ 1 - bit r x y k := by
      have hk := (nondeg k).2.2
      unfold bit
      split
      · exact hk
      · intro h; apply hk; linarith
    have step (z : Row I) := fourRows r P rect s x z i j hi hj hij
    have e := step y
    have f := step (flip i y)
    have g := step (flip j y)
    have h := step (flip i (flip j y))
    dsimp only at e f g h
    simp only [show (s.erase i).erase j = u from rfl, wi, wj, bit_out,
      (bit_other r x y hji).1, (bit_other r x y hij).1,
      (bit_other r x (flip j y) hji).1, ai, aj, neg_neg, sub_sub_cancel, ← sub_eq_add_neg] at f g h
    exact sub_eq_zero.mp (rectangle _ _ _ _ _ _ _ hw (hn i) (hn j) e f g h)

/-- Counts of both Boolean values in each column. With fixed row count
this carries the same data as the vector of sign sums. -/
abbrev Totals (I : Type) := I → Bool → ℕ
def count (x : Row I) : Totals I := fun i b => if x i = b then 1 else 0
def raw : List (Row I) → Totals I
  | [] => fun _ _ => 0
  | x :: xs => fun i b => count x i b + raw xs i b

variable (Ω : Finset (Row I)) (Q : Row I → Row I → ℝ)

/-- Finite expectation of an arbitrary statistic of the released counts,
sampling each row independently. Ω includes all possible outputs. -/
def release : List (Row I) → (Totals I → ℝ) → ℝ
  | [], F => F (fun _ _ => 0)
  | x :: xs, F => ∑ z ∈ Ω, Q x z * release xs (fun t => F (fun i b => count z i b + t i b))

def Hides (n : ℕ) : Prop :=
  ∀ (a b : List (Row I)), a.length = n → b.length = n → raw a = raw b →
    ∀ F, release Ω Q a F = release Ω Q b F

def agrees (s : Finset I) (z y : Row I) := ∀ i ∈ s, z i = y i

open scoped Classical in
noncomputable def cyl (x : Row I) (s : Finset I) (y : Row I) : ℝ :=
  ∑ z ∈ Ω, if agrees s z y then Q x z else 0

open scoped Classical in
noncomputable def extreme (s : Finset I) (y : Row I) (t : Totals I) : ℝ :=
  if ∀ i ∈ s, t i (!y i) = 0 then 1 else 0

omit [DecidableEq I] in
lemma release_zero (xs : List (Row I)) :
    release Ω Q xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [release, ih]

omit [DecidableEq I] in
lemma count_zero (z y : Row I) (i : I) :
    count z i (!y i) = 0 ↔ z i = y i := by
  unfold count
  cases z i <;> cases y i <;> decide

omit [DecidableEq I] in
lemma extreme_prod (s : Finset I) (y : Row I) (xs : List (Row I)) :
    release Ω Q xs (extreme s y) = (xs.map fun x => cyl Ω Q x s y).prod := by
  classical
  induction xs with
  | nil => simp [release, extreme]
  | cons x xs ih =>
    rw [release, List.map_cons, List.prod_cons, cyl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : agrees s z y
    · have hh : (fun t : Totals I => extreme s y (fun i b => count z i b + t i b)) =
          extreme s y := by
        funext t
        unfold extreme
        have h : (∀ i ∈ s, count z i (!y i) + t i (!y i) = 0) ↔
            ∀ i ∈ s, t i (!y i) = 0 := by
          simp only [Nat.add_eq_zero_iff, count_zero]
          exact ⟨fun a i hi => (a i hi).2, fun a i hi => ⟨hz i hi, a i hi⟩⟩
        simp only [h]
      rw [hh, ite_eq_left hz, ih]
    · have hh : (fun t : Totals I => extreme s y (fun i b => count z i b + t i b)) =
          fun _ => 0 := by
        funext t
        apply ite_eq_right
        intro h
        apply hz
        exact fun i hi => (count_zero z y i).mp (Nat.add_eq_zero_iff.mp (h i hi)).1
      rw [hh, ite_eq_right hz, release_zero, mul_zero, zero_mul]

/-- Cancel identical filler rows without assuming Q has full support. -/
theorem rectangles_of_hiding (m : ℕ) (hide : Hides Ω Q (m+2)) :
    Rectangles (cyl Ω Q) := by
  intro s x y i j hij
  by_cases hall : ∀ z, cyl Ω Q z s y = 0
  · simp only [hall]
  obtain ⟨z,hz⟩ := not_forall.mp hall
  let tail := List.replicate m z
  have he : raw (x :: flip i (flip j x) :: tail) = raw (flip j x :: flip i x :: tail) := by
    funext k b
    by_cases hk : k = j
    · subst k
      simp only [raw, count, flip, ite_eq_right (Ne.symm hij), ite_true]
      omega
    · by_cases hki : k = i
      · subst k; simp [raw, count, flip, hij]
      · simp [raw, count, flip, hk, hki]
  have h := hide _ _ (by simp [tail] : (x :: flip i (flip j x) :: tail).length = m+2)
    (by simp [tail] : (flip j x :: flip i x :: tail).length = m+2) he (extreme s y)
  simp only [extreme_prod, List.map_cons, List.prod_cons, tail,
    List.map_replicate, List.prod_replicate, ← mul_assoc] at h
  exact mul_right_cancel₀ (pow_ne_zero m hz) h

lemma cyl_split (x : Row I) (s : Finset I) (y : Row I) (i : I) (hi : i ∈ s) :
    cyl Ω Q x s y + cyl Ω Q x s (flip i y) = cyl Ω Q x (s.erase i) y := by
  classical
  unfold cyl
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have agree : agrees s z y ↔ agrees (s.erase i) z y ∧ z i = y i := by
    refine ⟨fun h => ⟨fun k hk => h k (Finset.mem_erase.mp hk).2, h i hi⟩, ?_⟩
    intro h k hk
    by_cases e : k = i
    · subst k; exact h.2
    · exact h.1 k (Finset.mem_erase.mpr ⟨e,hk⟩)
  have opp : agrees s z (flip i y) ↔ agrees (s.erase i) z y ∧ z i ≠ y i := by
    have c : z i = flip i y i ↔ z i ≠ y i := by
      simp only [flip, ite_true]
      cases z i <;> cases y i <;> decide
    constructor
    · intro h
      refine ⟨?_, c.mp (h i hi)⟩
      intro k hk
      obtain ⟨ne,hk'⟩ := Finset.mem_erase.mp hk
      simpa [flip, ne] using h k hk'
    · intro h k hk
      by_cases e : k = i
      · subst k; exact c.mpr h.2
      · simpa [flip,e] using h.1 k (Finset.mem_erase.mpr ⟨e,hk⟩)
  by_cases a : agrees (s.erase i) z y <;> by_cases b : z i = y i <;>
    simp [agree, opp, a, b]

/-- Necessity in Proposition 8. No privacy or positivity of joint
probabilities is used. Only the marginals must be nondegenerate and informative.
r i is the probability of responding truthfully in column i. -/
theorem exact_hiding_forces_independence
    (m : ℕ) (hide : Hides Ω Q (m+2))
    (mass : ∀ x, ∑ z ∈ Ω, Q x z = 1)
    (cal : ∀ x y i, cyl Ω Q x {i} y = bit r x y i)
    (gain : ∀ i, 1/2 < r i ∧ r i < 1)
    (s : Finset I) (x y : Row I) :
    cyl Ω Q x s y = ∏ k ∈ s, bit r x y k := by
  have h : ∀ i, 0 < r i ∧ r i < 1 ∧ r i ≠ 1 - r i := by
    intro i
    obtain ⟨a,b⟩ := gain i
    exact ⟨by linarith, b, by intro c; linarith⟩
  have e : ∀ x y, cyl Ω Q x ∅ y = 1 := by
    intro a b
    simp [cyl, agrees, mass]
  exact factor r (cyl Ω Q) h e cal (cyl_split Ω Q)
    (rectangles_of_hiding Ω Q m hide) s x y

#print axioms exact_hiding_forces_independence
end ExactHiding

