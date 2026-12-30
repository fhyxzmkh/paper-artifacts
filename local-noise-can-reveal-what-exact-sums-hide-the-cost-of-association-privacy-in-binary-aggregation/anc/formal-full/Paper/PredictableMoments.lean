import Paper.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff

set_option autoImplicit false
open scoped symmDiff

namespace Paper

variable {T : ℕ} {A : Fin T → Type*} [∀ t, Fintype (A t)]

noncomputable def predictableMonomial (s : Fin T → ((t : Fin T) → A t) → ℝ)
    (f : (t : Fin T) → A t → ℝ) (I : Finset (Fin T)) (w : (t : Fin T) → A t) : ℝ :=
  ∏ t ∈ I, s t w * f t (w t)

def Predictable (s : Fin T → ((t : Fin T) → A t) → ℝ) : Prop :=
  ∀ t w z, (∀ j, j < t → w j = z j) → s t w = s t z

noncomputable def independentWeight (p : (t : Fin T) → A t → ℝ) (w : (t : Fin T) → A t) : ℝ :=
  ∏ t, p t (w t)

omit [∀ t, Fintype (A t)] in
private theorem predictableMonomial_eq_prod (s : Fin T → ((t : Fin T) → A t) → ℝ)
    (f : (t : Fin T) → A t → ℝ) (I : Finset (Fin T)) (w : (t : Fin T) → A t) :
    predictableMonomial s f I w = ∏ t, if t ∈ I then s t w * f t (w t) else 1 := by
  classical
  rw [← Finset.prod_filter]
  simp [predictableMonomial]

theorem predictableMonomial_second_moment
    (p : (t : Fin T) → A t → ℝ) (s : Fin T → ((t : Fin T) → A t) → ℝ) (f : (t : Fin T) → A t → ℝ)
    (hs : ∀ t w, (s t w) ^ 2 = 1) (hp : ∀ t, ∑ a, p t a = 1) (I : Finset (Fin T)) :
    ∑ w, independentWeight p w * (predictableMonomial s f I w) ^ 2 =
      ∏ t ∈ I, ∑ a, p t a * (f t a) ^ 2 := by
  have h (w : (t : Fin T) → A t) : (predictableMonomial s f I w) ^ 2 =
      ∏ t, if t ∈ I then (f t (w t)) ^ 2 else 1 := by
    simp only [predictableMonomial_eq_prod, pow_two, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t _
    split
    · rw [← pow_two, mul_pow, hs, one_mul, pow_two]
    · norm_num
  simp only [h, independentWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t a => p t a * (if t ∈ I then (f t a) ^ 2 else 1))]
  have hi : I = Finset.univ.filter (fun t => t ∈ I) := by ext t; simp
  conv_rhs => rw [hi, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro t _
  by_cases ht : t ∈ I <;> simp [ht, hp]

private theorem sum_independent_split
    {B : Fin (T + 1) → Type*} [∀ t, Fintype (B t)]
    (p : (t : Fin (T + 1)) → B t → ℝ) (g : ((t : Fin (T + 1)) → B t) → ℝ) (j : Fin (T + 1)) :
    ∑ w, independentWeight p w * g w =
      ∑ z : (t : Fin T) → B (j.succAbove t), ((∏ t, p (j.succAbove t) (z t)) *
        ∑ a, p j a * g (j.insertNth a z)) := by
  classical
  let e := Fin.insertNthEquiv B j
  rw [← Fintype.sum_equiv e
    (fun az => independentWeight p (e az) * g (e az))
    (fun w => independentWeight p w * g w) (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [e, Fin.insertNthEquiv_apply, independentWeight]
  rw [Fin.prod_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

theorem predictableMonomial_cross_moment_zero [∀ t, Inhabited (A t)]
    (p : (t : Fin T) → A t → ℝ) (s : Fin T → ((t : Fin T) → A t) → ℝ) (f : (t : Fin T) → A t → ℝ)
    (hs : ∀ t w, (s t w) ^ 2 = 1) (hpred : Predictable s)
    (hmean : ∀ t, ∑ a, p t a * f t a = 0) {I J : Finset (Fin T)} (hIJ : I ≠ J) :
    ∑ w, independentWeight p w * (predictableMonomial s f I w * predictableMonomial s f J w) = 0 := by
  classical
  cases T with
  | zero => exact (hIJ (Subsingleton.elim I J)).elim
  | succ T =>
    have hS : (I ∆ J).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h
      exact hIJ (symmDiff_eq_bot.mp h)
    let m := (I ∆ J).max' hS
    have hm : m ∈ I ∆ J := Finset.max'_mem _ _
    let term (t : Fin (T + 1)) (w : (t : Fin (T + 1)) → A t) :=
      (if t ∈ I then s t w * f t (w t) else 1) *
      (if t ∈ J then s t w * f t (w t) else 1)
    have hpair (w : (t : Fin (T + 1)) → A t) :
        predictableMonomial s f I w * predictableMonomial s f J w = ∏ t, term t w := by
      simp only [predictableMonomial_eq_prod, term, Finset.prod_mul_distrib]
    have hsame (z : (j : Fin T) → A (m.succAbove j)) (a : A m) (t : Fin (T + 1)) (ht : t ≠ m) :
        m.insertNth (α := A) a z t = m.insertNth (α := A) default z t := by
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ht
      simp
    have hpre (z : (j : Fin T) → A (m.succAbove j)) (a : A m) (t : Fin (T + 1)) (ht : t ≤ m) :
        s t (m.insertNth (α := A) a z) = s t (m.insertNth (α := A) default z) :=
      hpred t _ _ fun j hj => hsame z a j (ne_of_lt (hj.trans_le ht))
    have hA (z : (j : Fin T) → A (m.succAbove j)) (a : A m) (t : Fin (T + 1)) (ht : t ≠ m) :
        term t (m.insertNth (α := A) a z) = term t (m.insertNth (α := A) default z) := by
      by_cases hab : t ∈ I ∆ J
      · have hle : t ≤ m := Finset.le_max' _ _ hab
        simp only [term, hpre z a t hle, hsame z a t ht]
      · have hmem : t ∈ I ↔ t ∈ J := by
          constructor
          · intro hi
            by_contra hj
            exact hab (Finset.mem_symmDiff.mpr (Or.inl ⟨hi, hj⟩))
          · intro hj
            by_contra hi
            exact hab (Finset.mem_symmDiff.mpr (Or.inr ⟨hj, hi⟩))
        by_cases hI : t ∈ I
        · have hJ := hmem.mp hI
          simp only [term, hI, hJ, ite_true, ← pow_two, mul_pow, hs, one_mul, hsame z a t ht]
        · have hJ : t ∉ J := fun h => hI (hmem.mpr h)
          simp only [term, hI, hJ, ite_false]
    have hmA (z : (j : Fin T) → A (m.succAbove j)) (a : A m) : term m (m.insertNth (α := A) a z) = s m (m.insertNth (α := A) default z) * f m a := by
      rcases Finset.mem_symmDiff.mp hm with ⟨hI, hJ⟩ | ⟨hJ, hI⟩ <;>
        simp [term, hI, hJ, hpre z a m le_rfl]
    simp only [hpair, sum_independent_split _ _ m]
    apply Finset.sum_eq_zero
    intro z _
    have hf (a : A m) : ∏ t, term t (m.insertNth (α := A) a z) =
        (s m (m.insertNth (α := A) default z) * f m a) *
          ∏ t ∈ Finset.univ.erase m, term t (m.insertNth (α := A) default z) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun t => term t (m.insertNth (α := A) a z)) (Finset.mem_univ m),
        hmA]
      congr 1
      apply Finset.prod_congr rfl
      intro t ht
      exact hA z a t (Finset.mem_erase.mp ht).1
    have hz (a : A m) : p m a * (∏ t, term t (m.insertNth (α := A) a z)) =
        (s m (m.insertNth (α := A) default z) * ∏ t ∈ Finset.univ.erase m, term t (m.insertNth (α := A) default z)) *
          (p m a * f m a) := by
      rw [hf]
      ring
    simp only [hz, ← Finset.mul_sum, hmean, mul_zero]

end Paper