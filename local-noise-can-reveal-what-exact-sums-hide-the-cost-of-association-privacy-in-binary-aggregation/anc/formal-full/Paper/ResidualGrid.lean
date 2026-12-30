import Paper.FairGrid

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

abbrev ResidualMatrix (n T : ℕ) := Fin n → Fin T → Option Bool

abbrev FairCells (b : ResidualMatrix n T) (t : Fin T) := {j : Fin n // b j t = none}

noncomputable def fairCellCount (b : ResidualMatrix n T) (t : Fin T) : ℕ :=
  Fintype.card (FairCells b t)

noncomputable def fairCellEquiv (b : ResidualMatrix n T) (t : Fin T) :
    FairCells b t ≃ Fin (fairCellCount b t) := Fintype.equivFin _

noncomputable def completeFairGrid (b : ResidualMatrix n T) (w : FairGrid (fairCellCount b)) :
    Matrix n T :=
  fun j t => if h : b j t = none then w t (fairCellEquiv b t ⟨j, h⟩) else (b j t).getD false

def Compatible (b : ResidualMatrix n T) (u : Matrix n T) : Prop :=
  ∀ j t v, b j t = some v → u j t = v

theorem completeFairGrid_compatible (b : ResidualMatrix n T) (w : FairGrid (fairCellCount b)) :
    Compatible b (completeFairGrid b w) := by
  intro j t v h
  simp [completeFairGrid, h]

noncomputable def compatibleEquivFairGrid (b : ResidualMatrix n T) :
    FairGrid (fairCellCount b) ≃ {u : Matrix n T // Compatible b u} where
  toFun w := ⟨completeFairGrid b w, completeFairGrid_compatible b w⟩
  invFun u := fun t i => u.val ((fairCellEquiv b t).symm i).val t
  left_inv w := by
    funext t i
    simp [completeFairGrid, ((fairCellEquiv b t).symm i).property]
  right_inv u := by
    apply Subtype.ext
    funext j t
    by_cases h : b j t = none
    · simp [completeFairGrid, h]
    · cases hb : b j t with
      | none => exact (h hb).elim
      | some v => simpa [completeFairGrid, hb] using (u.property j t v hb).symm

def restorePublicCount (n : ℕ) (z : ℤ) : Fin (n + 1) := Fin.ofNat (n + 1) z.toNat

@[simp] theorem restorePublicCount_val (k : Fin (n + 1)) : restorePublicCount n k.val = k := by
  ext
  simp [restorePublicCount, Fin.ofNat, Nat.mod_eq_of_lt k.isLt]

noncomputable def residualRule (a : FeedbackRule n T) (b : ResidualMatrix n T) :
    FixedResidualRule (fairCellCount b) where
  offset t p := ((Finset.univ.filter fun j => b j t ≠ none ∧
    orientFair (a t (fun s => restorePublicCount n (p s)) j) ((b j t).getD false) = true).card : ℤ)
  raw t p i := a t (fun s => restorePublicCount n (p s)) ((fairCellEquiv b t).symm i).val

private theorem binaryCount_fin_sum {m : ℕ} (v : Fin m → Bool) :
    ((binaryCount v).val : ℤ) = ∑ j, if v j = true then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [binaryCount]

private theorem count_completeFairGrid (b : ResidualMatrix n T) (w : FairGrid (fairCellCount b))
    (t : Fin T) (x : Fin n → Bool) :
    ((binaryCount (fun j => orientFair (x j) (completeFairGrid b w j t))).val : ℤ) =
      ((binaryCount (fun i => orientFair (x ((fairCellEquiv b t).symm i).val) (w t i))).val : ℤ) +
      ((Finset.univ.filter fun j => b j t ≠ none ∧
          orientFair (x j) ((b j t).getD false) = true).card : ℤ) := by
  classical
  rw [binaryCount_fin_sum, binaryCount_fin_sum]
  have he (j : Fin n) :
      (if orientFair (x j) (completeFairGrid b w j t) = true then (1 : ℤ) else 0) =
        (if h : b j t = none then
          if orientFair (x j) (w t (fairCellEquiv b t ⟨j, h⟩)) = true then 1 else 0
          else 0) +
        (if b j t ≠ none ∧ orientFair (x j) ((b j t).getD false) = true then 1 else 0) := by
    by_cases h : b j t = none <;> simp [completeFairGrid, h]
  simp only [he, Finset.sum_add_distrib]
  congr 1
  · let A (j : Fin n) : ℤ := if orientFair (x j) (completeFairGrid b w j t) = true then 1 else 0
    have hp (j : Fin n) : (if h : b j t = none then
          if orientFair (x j) (w t (fairCellEquiv b t ⟨j, h⟩)) = true then (1 : ℤ) else 0 else 0) =
        if b j t = none then A j else 0 := by
      by_cases h : b j t = none <;> simp [h, A, completeFairGrid]
    simp only [hp]
    rw [← Finset.sum_filter,
      Finset.sum_subtype (p := fun j : Fin n => b j t = none) (Finset.univ.filter (fun j : Fin n => b j t = none)) (fun j => by simp) A]
    refine Fintype.sum_equiv (fairCellEquiv b t) (fun j => A j.val)
      (fun i => if orientFair (x ((fairCellEquiv b t).symm i).val) (w t i) = true then (1 : ℤ) else 0)
      (fun j => ?_)
    simp [A, completeFairGrid, j.property]
  · rw [← Finset.sum_filter]
    simp

theorem transcript_completeFairGrid (a : FeedbackRule n T) (b : ResidualMatrix n T)
    (w : FairGrid (fairCellCount b)) :
    fairGridPath (residualRule a b) w =
      fun t => ((transcript a (completeFairGrid b w) t).val : ℤ) := by
  have ht (l : ℕ) : ∀ t : Fin T, t.val = l →
      fairGridPath (residualRule a b) w t = ((transcript a (completeFairGrid b w) t).val : ℤ) := by
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      intro t he
      have hp : (fun s => restorePublicCount n (integerPrefix (fairGridPath (residualRule a b) w) t s)) =
          publicPrefix (transcript a (completeFairGrid b w)) t := by
        funext s
        unfold integerPrefix publicPrefix
        rw [ih s.val (he ▸ s.isLt) ⟨s.val, s.isLt.trans t.isLt⟩ rfl,
          restorePublicCount_val]
      rw [fairGridPath_apply, transcript_apply]
      change ((binaryCount (fun i => orientFair
          (a t (fun s => restorePublicCount n (integerPrefix (fairGridPath (residualRule a b) w) t s))
            ((fairCellEquiv b t).symm i).val) (w t i))).val : ℤ) +
          ((Finset.univ.filter fun j => b j t ≠ none ∧ orientFair
            (a t (fun s => restorePublicCount n (integerPrefix (fairGridPath (residualRule a b) w) t s)) j)
            ((b j t).getD false) = true).card : ℤ) = _
      rw [hp]
      exact (count_completeFairGrid b w t (a t (publicPrefix (transcript a (completeFairGrid b w)) t))).symm
  exact funext fun t => ht t.val t rfl

end Paper
