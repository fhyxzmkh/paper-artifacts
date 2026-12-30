import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Paper

variable {T k : ℕ}

def wordMultiplicity (w : Fin k → Fin T) (t : Fin T) : ℕ :=
  ∑ i, if w i = t then 1 else 0

abbrev EvenWords (T k : ℕ) := {w : Fin k → Fin T // ∀ t, Even (wordMultiplicity w t)}

abbrev FreshLetter {T k : ℕ} (w : Fin k → Fin T) := {t : Fin T // ∀ i, w i ≠ t}

theorem wordMultiplicity_sum (w : Fin k → Fin T) : ∑ t, wordMultiplicity w t = k := by
  classical
  unfold wordMultiplicity
  rw [Finset.sum_comm]
  simp

theorem wordMultiplicity_zero_iff (w : Fin k → Fin T) (t : Fin T) :
    wordMultiplicity w t = 0 ↔ ∀ i, w i ≠ t := by
  classical
  unfold wordMultiplicity
  rw [Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, ite_eq_right_iff, one_ne_zero, imp_false]

theorem wordMultiplicity_snoc (w : Fin k → Fin T) (a t : Fin T) :
    wordMultiplicity (Fin.snoc w a) t = wordMultiplicity w t + if a = t then 1 else 0 := by
  unfold wordMultiplicity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem wordMultiplicity_insertNth (w : Fin k → Fin T) (a t : Fin T) (i : Fin (k+1)) :
    wordMultiplicity (i.insertNth a w) t = (if a = t then 1 else 0) + wordMultiplicity w t := by
  unfold wordMultiplicity
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

def insertFreshTwice (w : Fin k → Fin T) (a : Fin T) (i : Fin (k+1)) : Fin (k+2) → Fin T :=
  Fin.snoc (i.insertNth a w) a

theorem wordMultiplicity_insertFreshTwice (w : Fin k → Fin T) (a t : Fin T) (i : Fin (k+1)) :
    wordMultiplicity (insertFreshTwice w a i) t = (if a = t then 2 else 0) + wordMultiplicity w t := by
  rw [insertFreshTwice, wordMultiplicity_snoc, wordMultiplicity_insertNth]
  split <;> omega

def evenWordInsertion {T k : ℕ} :
    (Σ w : EvenWords T k, FreshLetter w.val × Fin (k+1)) → EvenWords T (k+2) :=
  fun ⟨w, a, i⟩ => ⟨insertFreshTwice w.val a.val i, fun t => by
    rw [wordMultiplicity_insertFreshTwice]
    split
    · exact (by decide : Even (2 : ℕ)).add (w.property t)
    · simpa only [zero_add] using w.property t⟩

theorem evenWordInsertion_injective (T k : ℕ) : Function.Injective (@evenWordInsertion T k) := by
  rintro ⟨w, a, i⟩ ⟨v, b, j⟩ he
  have hh : insertFreshTwice w.val a.val i = insertFreshTwice v.val b.val j :=
    congrArg Subtype.val he
  have hab : a.val = b.val := by
    have hl := congrFun hh (Fin.last (k+1))
    simpa only [insertFreshTwice, Fin.snoc_last] using hl
  have hi : i = j := by
    by_contra h
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h
    have hh' := congrFun hh i.castSucc
    simp only [insertFreshTwice, Fin.snoc_castSucc, Fin.insertNth_apply_same] at hh'
    rw [← hl, Fin.insertNth_apply_succAbove] at hh'
    exact b.property l (hh'.symm.trans hab)
  subst j
  have hv : w.val = v.val := by
    funext l
    have hl := congrFun hh (i.succAbove l).castSucc
    simpa only [insertFreshTwice, Fin.snoc_castSucc, Fin.insertNth_apply_succAbove] using hl
  have hW : w = v := Subtype.ext hv
  subst v
  have hA : a = b := Subtype.ext hab
  subst b
  rfl

theorem freshLetter_card_lower {r : ℕ} (w : EvenWords T (2*r)) :
    T - r ≤ Fintype.card (FreshLetter w.val) := by
  classical
  let S := (Finset.univ : Finset (Fin T)).filter (fun t => 0 < wordMultiplicity w.val t)
  have hmin (t : Fin T) (ht : t ∈ S) : 2 ≤ wordMultiplicity w.val t := by
    have hpos := (Finset.mem_filter.mp ht).2
    obtain ⟨a, ha⟩ := w.property t
    omega
  have hsum : S.card * 2 ≤ 2*r := by
    calc
      _ = ∑ _ ∈ S, 2 := by simp
      _ ≤ ∑ t ∈ S, wordMultiplicity w.val t := Finset.sum_le_sum hmin
      _ ≤ ∑ t, wordMultiplicity w.val t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
      _ = _ := wordMultiplicity_sum w.val
  have hf : Fintype.card (FreshLetter w.val) = T - S.card := by
    rw [Fintype.card_subtype]
    rw [show (Finset.univ.filter (fun t : Fin T => ∀ i, w.val i ≠ t)) = Sᶜ from by
      ext t
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt,
        Nat.le_zero, wordMultiplicity_zero_iff]]
    rw [Finset.card_compl, Fintype.card_fin]
  omega

/-- Insert a fresh symbol at one of the existing positions and at the end.
The last symbol identifies the new pair, so the map is injective. -/
theorem evenWords_card_step (T r : ℕ) :
    (T-r) * (2*r+1) * Fintype.card (EvenWords T (2*r)) ≤ Fintype.card (EvenWords T (2*r+2)) := by
  classical
  refine le_trans ?_ (Fintype.card_le_of_injective _ (evenWordInsertion_injective T (2*r)))
  rw [Fintype.card_sigma, show (T-r) * (2*r+1) * Fintype.card (EvenWords T (2*r)) =
    ∑ _ : EvenWords T (2*r), (T-r) * (2*r+1) by simp [Nat.mul_comm]]
  apply Finset.sum_le_sum
  intro w _
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (freshLetter_card_lower w)

end Paper
