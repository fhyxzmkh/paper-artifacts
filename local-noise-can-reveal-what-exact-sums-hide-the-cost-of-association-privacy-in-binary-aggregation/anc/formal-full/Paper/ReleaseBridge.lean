import Paper.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

/-- Both Boolean counts, as used by the original list-based proof. -/
def totalsOfCounts (k : Counts n T) : ExactHiding.Totals (Fin T) :=
  fun t b => if b then (k t).val else n - (k t).val

theorem totalsOfCounts_injective : Function.Injective (@totalsOfCounts n T) := by
  intro k k' h
  funext t
  exact Fin.ext (congrFun (congrFun h t) true)

theorem raw_ofFn (x : Matrix n T) (t : Fin T) (b : Bool) :
    ExactHiding.raw (List.ofFn x) t b = ∑ i, if x i t = b then 1 else 0 := by
  induction n with
  | zero => simp [List.ofFn_zero, ExactHiding.raw]
  | succ n ih =>
    simp only [List.ofFn_succ, ExactHiding.raw, ExactHiding.count, Fin.sum_univ_succ, ih]

private theorem raw_ofFn_eq_card (x : Matrix n T) (t : Fin T) (b : Bool) :
    ExactHiding.raw (List.ofFn x) t b = (Finset.univ.filter fun i => x i t = b).card := by
  rw [raw_ofFn, ← Finset.sum_filter]
  simp

theorem raw_ofFn_eq_totals (x : Matrix n T) :
    ExactHiding.raw (List.ofFn x) = totalsOfCounts (counts x) := by
  funext t b
  cases b with
  | true => exact raw_ofFn_eq_card x t true
  | false =>
    rw [raw_ofFn_eq_card]
    change (Finset.univ.filter fun i => x i t = false).card = n - countPos x t
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i t = true)
    have hb (i : Fin n) : (¬ x i t = true) ↔ x i t = false := by cases x i t <;> decide
    simp only [hb, Finset.card_univ, Fintype.card_fin] at h
    unfold countPos
    omega

theorem raw_ofFn_eq_iff_counts_eq (x x' : Matrix n T) :
    ExactHiding.raw (List.ofFn x) = ExactHiding.raw (List.ofFn x') ↔ counts x = counts x' := by
  simp only [raw_ofFn_eq_totals, totalsOfCounts_injective.eq_iff]

private theorem ofFn_matrix (xs : List (Row T)) (h : xs.length = n) :
    ∃ x : Matrix n T, List.ofFn x = xs := by
  subst n
  exact ⟨xs.get, List.ofFn_get xs⟩

private theorem release_ofFn (Q : Channel T) (x : Matrix n T)
    (f : ExactHiding.Totals (Fin T) → ℝ) :
    ExactHiding.release Finset.univ Q.weight (List.ofFn x) f =
      ∑ y : Matrix n T, outputWeight Q x y * f (ExactHiding.raw (List.ofFn y)) := by
  classical
  induction n generalizing f with
  | zero => simp [List.ofFn_zero, ExactHiding.release, ExactHiding.raw, outputWeight]
  | succ n ih =>
    rw [List.ofFn_succ, ExactHiding.release]
    simp only [ih, Finset.mul_sum]
    let e : Row T × Matrix n T ≃ Matrix (n + 1) T := Fin.consEquiv (fun _ : Fin (n + 1) => Row T)
    rw [← Fintype.sum_equiv e
      (fun p => outputWeight Q x (e p) * f (ExactHiding.raw (List.ofFn (e p))))
      (fun y => outputWeight Q x y * f (ExactHiding.raw (List.ofFn y))) (fun _ => rfl),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro y _
    simp [e, Fin.consEquiv_apply, outputWeight, Fin.prod_univ_succ, List.ofFn_succ,
      ExactHiding.raw, mul_assoc]

/-- Expectations in the count model agree with the original recursion on rows. -/
theorem release_ofFn_eq_expect (Q : Channel T) (x : Matrix n T)
    (f : ExactHiding.Totals (Fin T) → ℝ) :
    ExactHiding.release Finset.univ Q.weight (List.ofFn x) f =
      expect Q x (fun k => f (totalsOfCounts k)) := by
  rw [release_ofFn, expect_eq_sum_outputWeight]
  simp only [raw_ofFn_eq_totals]

theorem releaseMass_eq_expect_indicator (Q : Channel T) (x : Matrix n T) (k : Counts n T) :
    releaseMass Q x k = expect Q x (fun j => if j = k then 1 else 0) := by
  classical
  rw [expect_eq_sum_outputWeight]
  unfold releaseMass
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : counts y = k <;> simp [h]

theorem hides_iff_releaseMass_eq (Q : Channel T) (n : ℕ) :
    Hides Q n ↔ ∀ x x' : Matrix n T, counts x = counts x' → releaseMass Q x = releaseMass Q x' := by
  classical
  constructor
  · intro h x x' he
    funext k
    have hh := h (List.ofFn x) (List.ofFn x') List.length_ofFn List.length_ofFn
      ((raw_ofFn_eq_iff_counts_eq _ _).2 he) (fun t => if t = totalsOfCounts k then 1 else 0)
    simp only [release_ofFn_eq_expect, totalsOfCounts_injective.eq_iff] at hh
    simpa only [← releaseMass_eq_expect_indicator] using hh
  · intro h a b ha hb hab f
    obtain ⟨x, rfl⟩ := ofFn_matrix a ha
    obtain ⟨x', rfl⟩ := ofFn_matrix b hb
    have he := h x x' ((raw_ofFn_eq_iff_counts_eq _ _).1 hab)
    simp only [release_ofFn_eq_expect, expect, he]

theorem D_eq_zero_iff_hides (Q : Channel T) (n : ℕ) : D Q n = 0 ↔ Hides Q n :=
  (D_eq_zero_iff Q n).trans (hides_iff_releaseMass_eq Q n).symm

end Paper