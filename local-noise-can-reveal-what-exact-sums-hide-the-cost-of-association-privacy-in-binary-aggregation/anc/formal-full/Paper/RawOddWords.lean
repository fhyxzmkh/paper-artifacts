import Paper.EvenMoments
import Paper.ColumnPermutation

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T k : ℕ}

abbrev OddWordFiber (T k : ℕ) (I : Finset (Fin T)) := {w : Fin k → Fin T // oddLetters w = I}

noncomputable def oddWordCount (k : ℕ) (I : Finset (Fin T)) : ℕ :=
  Fintype.card (OddWordFiber T k I)

@[simp] theorem mem_oddLetters (w : Fin k → Fin T) (t : Fin T) :
    t ∈ oddLetters w ↔ ¬ Even (wordMultiplicity w t) := by simp [oddLetters]

theorem oddLetters_card_le (w : Fin k → Fin T) : (oddLetters w).card ≤ k := by
  calc
    _ = ∑ _t ∈ oddLetters w, 1 := by simp
    _ ≤ ∑ t ∈ oddLetters w, wordMultiplicity w t := by
      apply Finset.sum_le_sum
      intro t ht
      have he := (mem_oddLetters w t).1 ht
      by_contra! hn
      have hz : wordMultiplicity w t = 0 := by omega
      exact he (hz.symm ▸ (by decide : Even (0 : ℕ)))
    _ ≤ ∑ t, wordMultiplicity w t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := wordMultiplicity_sum w

private theorem multiplicity_removeNth (w : Fin (k+1) → Fin T) (i : Fin (k+1)) (t : Fin T) :
    wordMultiplicity w t =
      (if w i = t then 1 else 0) + wordMultiplicity (Fin.removeNth i w) t := by
  conv_lhs => rw [← Fin.insertNth_self_removeNth i w, wordMultiplicity_insertNth]

private theorem oddLetters_removeNth_of_odd {w : Fin (k+1) → Fin T} (i : Fin (k+1))
    (ht : w i ∈ oddLetters w) : oddLetters (Fin.removeNth i w) = (oddLetters w).erase (w i) := by
  ext t
  rw [mem_oddLetters, Finset.mem_erase, mem_oddLetters, multiplicity_removeNth w i]
  by_cases h : w i = t
  · subst t
    rw [mem_oddLetters, multiplicity_removeNth w i (w i)] at ht
    simp only [ite_true] at ht ⊢
    simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_not]
    have hf := Nat.not_even_iff_odd.mp ht
    obtain ⟨r,hr⟩ := hf
    exact ⟨r, by omega⟩
  · simp [h, Ne.symm h]

private noncomputable def oddOccurrence {I : Finset (Fin T)} {t : Fin T} (ht : t ∈ I)
    (w : OddWordFiber T (k+1) I) : {i : Fin (k+1) // w.val i = t} := by
  classical
  have htw : t ∈ oddLetters w.val := w.property.symm ▸ ht
  have hex : ∃ i, w.val i = t := by
    by_contra! h
    have hz := (wordMultiplicity_zero_iff w.val t).2 h
    exact (mem_oddLetters w.val t).1 htw (hz.symm ▸ (by decide : Even (0 : ℕ)))
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def oddFiberDelete {I : Finset (Fin T)} {t : Fin T} (ht : t ∈ I)
    (w : OddWordFiber T (k+1) I) : Fin (k+1) × OddWordFiber T k (I.erase t) := by
  let i := oddOccurrence ht w
  have htw : t ∈ oddLetters w.val := w.property.symm ▸ ht
  exact ⟨i.val, ⟨Fin.removeNth i.val w.val,
    (oddLetters_removeNth_of_odd i.val (i.property.symm ▸ htw)).trans (by rw [i.property,w.property])⟩⟩

private theorem oddFiberDelete_reconstruct {I : Finset (Fin T)} {t : Fin T} (ht : t ∈ I)
    (w : OddWordFiber T (k+1) I) :
    (oddFiberDelete ht w).1.insertNth t (oddFiberDelete ht w).2.val = w.val := by
  let i := oddOccurrence ht w
  exact (congrArg (fun a => i.val.insertNth a (Fin.removeNth i.val w.val)) i.property.symm).trans
    (Fin.insertNth_self_removeNth i.val w.val)

theorem oddWordCount_delete_le {I : Finset (Fin T)} {t : Fin T} (ht : t ∈ I) (k : ℕ) :
    oddWordCount (k+1) I ≤ (k+1)*oddWordCount k (I.erase t) := by
  have hi : Function.Injective (oddFiberDelete (k := k) ht) := by
    intro w v h
    apply Subtype.ext
    rw [← oddFiberDelete_reconstruct ht w, ← oddFiberDelete_reconstruct ht v, h]
  simpa only [oddWordCount, Fintype.card_prod, Fintype.card_fin]
    using Fintype.card_le_of_injective _ hi

theorem oddWordCount_le_even_after_delete (k B : ℕ) (hkB : k ≤ B) (I : Finset (Fin T)) :
    oddWordCount k I ≤ B^I.card * oddWordCount (k-I.card) (∅ : Finset (Fin T)) := by
  induction k generalizing I with
  | zero =>
    by_cases h : Nonempty (OddWordFiber T 0 I)
    · obtain ⟨w⟩ := h
      have he := oddLetters_card_le w.val
      rw [w.property] at he
      rw [Finset.card_eq_zero.mp (by omega : I.card = 0)]
      simp
    · rw [show oddWordCount 0 I = 0 from Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)]
      exact Nat.zero_le _
  | succ k ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨t,ht⟩ := hI
      have hc := Finset.card_erase_of_mem ht
      have hp : 0 < I.card := Finset.card_pos.mpr ⟨t,ht⟩
      calc
        _ ≤ (k+1)*oddWordCount k (I.erase t) := oddWordCount_delete_le ht k
        _ ≤ B * (B^(I.erase t).card * oddWordCount (k-(I.erase t).card) (∅ : Finset (Fin T))) :=
          Nat.mul_le_mul hkB (ih (by omega) _)
        _ = _ := by
          rw [show k-(I.erase t).card = k+1-I.card by omega,
            ← mul_assoc, ← pow_succ', show (I.erase t).card+1 = I.card by omega]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
      simp

theorem oddWordCount_empty_eq_evenWords (T k : ℕ) :
    oddWordCount k (∅ : Finset (Fin T)) = Fintype.card (EvenWords T k) := by
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun w => oddLetters_eq_empty_iff w))

theorem oddLetters_postcomp {T k : ℕ} (e : Equiv.Perm (Fin T)) (w : Fin k → Fin T) :
    oddLetters (e ∘ w) = (oddLetters w).map e.toEmbedding := by
  ext t
  obtain ⟨u, rfl⟩ := e.surjective t
  have hm : wordMultiplicity (e ∘ w) (e u) = wordMultiplicity w u := by
    unfold wordMultiplicity
    simp only [Function.comp_apply, e.apply_eq_iff_eq]
  rw [mem_oddLetters, hm, Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_oddLetters]

theorem oddWordCount_eq_of_card_eq (k : ℕ) {I J : Finset (Fin T)} (hcard : I.card = J.card) :
    oddWordCount k I = oddWordCount k J := by
  classical
  let f (t : Fin T) := decide (t ∈ I)
  let g (t : Fin T) := decide (t ∈ J)
  have hC : (Finset.univ.filter fun t => f t = true).card =
      (Finset.univ.filter fun t => g t = true).card := by simpa [f,g] using hcard
  obtain ⟨e, he⟩ := exists_perm_of_count_true_eq f g hC
  have hh (t : Fin T) : e t ∈ J ↔ t ∈ I := by
    simpa only [f,g,decide_eq_decide] using he t
  have heI : I.map e.toEmbedding = J := by
    ext t
    obtain ⟨u,rfl⟩ := e.surjective t
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact (hh u).symm
  have heJ : J.map e.symm.toEmbedding = I := by
    rw [← heI, Finset.map_map]
    simp
  let E : OddWordFiber T k I ≃ OddWordFiber T k J :=
    { toFun := fun w => ⟨e ∘ w.val, by rw [oddLetters_postcomp, w.property,heI]⟩
      invFun := fun w => ⟨e.symm ∘ w.val, by rw [oddLetters_postcomp, w.property,heJ]⟩
      left_inv := fun w => Subtype.ext (funext fun i => e.symm_apply_apply (w.val i))
      right_inv := fun w => Subtype.ext (funext fun i => e.apply_symm_apply (w.val i)) }
  exact Fintype.card_congr E

theorem oddWordCount_eq_zero_of_lt_card (k : ℕ) {I : Finset (Fin T)} (h : k < I.card) :
    oddWordCount k I = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun w => (not_le.mpr h) (w.property ▸ oddLetters_card_le w.val)⟩

theorem evenWordCount_length_even {k : ℕ} (h : 0 < Fintype.card (EvenWords T k)) : Even k := by
  let w : EvenWords T k := Classical.choice (Fintype.card_pos_iff.mp h)
  rw [← wordMultiplicity_sum w.val]
  have he (A : Finset (Fin T)) : Even (∑ t ∈ A, wordMultiplicity w.val t) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih => rw [Finset.sum_insert ha]; exact (w.property a).add ih
  exact he _

end Paper

