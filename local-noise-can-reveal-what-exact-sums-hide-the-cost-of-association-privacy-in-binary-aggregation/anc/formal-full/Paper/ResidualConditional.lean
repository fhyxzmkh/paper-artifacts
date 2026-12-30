import Paper.ResidualGrid
import Paper.FixedResidualTV
import Paper.SmoothingMixture
import Paper.FairAuxiliary

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

open scoped Classical in
theorem completionMatrix_weight (b : ResidualMatrix n T) (u : Matrix n T) :
    (∏ j, completionRowMass (b j) (u j)) =
      if Compatible b u then fairGridWeight (fairCellCount b) else 0 := by
  classical
  by_cases h : Compatible b u
  · rw [ite_eq_left h]
    unfold completionRowMass fairGridWeight
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro t _
    have he (j : Fin n) : completionBitMass (b j t) (u j t) =
        if b j t = none then (1 / 2 : ℝ) else 1 := by
      cases hb : b j t with
      | none => simp [completionBitMass]
      | some v => simp [completionBitMass, h j t v hb]
    simp only [he, ← Finset.prod_filter, Finset.prod_const, fairSampleWeight, fairCellCount,
      Fintype.card_subtype]
  · rw [ite_eq_right h]
    unfold Compatible at h
    push Not at h
    obtain ⟨j, t, v, hb, hu⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [completionBitMass, hb, hu]))

noncomputable def conditionalResidualMass (a : FeedbackRule n T) (b : ResidualMatrix n T)
    (i : Fin n) (q : MaskLaw T) : Counts n T → ℝ :=
  pushMass (transcript a) (fun u => (∏ j, completionRowMass (b j) (u j)) * q.density (u i))

private theorem residualMass_eq_grid (a : FeedbackRule n T) (b : ResidualMatrix n T)
    (i : Fin n) (hi : ∀ t, b i t = none) (q : MaskLaw T) (k : Counts n T) :
    conditionalResidualMass a b i q k =
      pushMass (fun w => transcript a (completeFairGrid b w))
        (fun w => fairGridWeight (fairCellCount b) * q.density (fun t =>
          w t (fairCellEquiv b t ⟨i, hi t⟩))) k := by
  classical
  let z (u : Matrix n T) : ℝ :=
    if transcript a u = k then fairGridWeight (fairCellCount b) * q.density (u i) else 0
  unfold conditionalResidualMass pushMass
  calc
    _ = ∑ u : Matrix n T, if Compatible b u then z u else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      dsimp only
      rw [completionMatrix_weight]
      by_cases h : Compatible b u <;> by_cases hz : transcript a u = k <;> simp [h, hz, z]
    _ = ∑ u : {u : Matrix n T // Compatible b u}, z u.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p := Compatible b) _ (fun u => by simp) z
    _ = _ := by
      refine Fintype.sum_equiv (compatibleEquivFairGrid b).symm _ _ (fun u => ?_)
      have hcomp : completeFairGrid b ((compatibleEquivFairGrid b).symm u) = u.val :=
        congrArg Subtype.val ((compatibleEquivFairGrid b).apply_symm_apply u)
      have hirow : (fun t => ((compatibleEquivFairGrid b).symm u) t
          (fairCellEquiv b t ⟨i, hi t⟩)) = u.val i := by
        funext t
        change u.val ((fairCellEquiv b t).symm (fairCellEquiv b t ⟨i, hi t⟩)).val t = _
        rw [Equiv.symm_apply_apply]
      simp only [z, hcomp, hirow]

private theorem pushMass_comp_finite {A B C : Type*} [Fintype A] [Fintype B]
    (f : A → B) (g : B → C) (p : A → ℝ) :
    pushMass (g ∘ f) p = pushMass g (pushMass f p) := by
  classical
  funext c
  unfold pushMass
  have h (b : B) : (if g b = c then (∑ a, if f a = b then p a else 0) else 0) =
      ∑ a, if f a = b then (if g b = c then p a else 0) else 0 := by
    by_cases hb : g b = c <;> simp [hb]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [Function.comp_apply]

private theorem transcript_as_counts (a : FeedbackRule n T) (b : ResidualMatrix n T) :
    (fun w => transcript a (completeFairGrid b w)) =
      (fun k t => restorePublicCount n (recoverOffsets (residualRule a b).offset (fiberIntegers k) t)) ∘
        observedFairCounts (residualRule a b) := by
  funext w t
  have he := (fairGridPath_eq_of_observedFairCounts (residualRule a b) w _).1 rfl
  have hpath := congrFun ((transcript_completeFairGrid a b w).symm.trans he) t
  change _ = restorePublicCount n _
  rw [← hpath, restorePublicCount_val]

theorem conditionalResidual_TV (a : FeedbackRule n T) (b : ResidualMatrix n T)
    (i : Fin n) (hi : ∀ t, b i t = none) (q p : MaskLaw T) :
    TV (conditionalResidualMass a b i q) (conditionalResidualMass a b i p) ≤
      Real.sqrt (∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅,
        (walshGap q p I)^2 * ∏ t ∈ I, 1 / (fairCellCount b t : ℝ)) / 2 := by
  let j : (t : Fin T) → Fin (fairCellCount b t) := fun t => fairCellEquiv b t ⟨i, hi t⟩
  let weight (r : MaskLaw T) (w : FairGrid (fairCellCount b)) :=
    fairGridWeight (fairCellCount b) * r.density (fun t => w t (j t))
  let g (k : (t : Fin T) → Fin (fairCellCount b t + 1)) (t : Fin T) :=
    restorePublicCount n (recoverOffsets (residualRule a b).offset (fiberIntegers k) t)
  have hr (r : MaskLaw T) : conditionalResidualMass a b i r =
      pushMass g (pushMass (observedFairCounts (residualRule a b)) (weight r)) := by
    rw [← pushMass_comp_finite]
    funext k
    rw [residualMass_eq_grid a b i hi r k]
    change pushMass (fun w => transcript a (completeFairGrid b w)) (weight r) k = _
    rw [transcript_as_counts]
  rw [hr, hr]
  refine (TV_pushMass_le g _ _).trans ?_
  have hv := fixedResidual_counts_TV (residualRule a b) j q.density p.density
  have hsum :
      ∑ I : Finset (Fin T), (walshGap q p I)^2 * ∏ t ∈ I, 1 / (fairCellCount b t : ℝ) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅,
        (walshGap q p I)^2 * ∏ t ∈ I, 1 / (fairCellCount b t : ℝ) := by
    classical
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin T)))]
    simp [walshGap_eq_moment_sub]
  change _ ≤ Real.sqrt (∑ I : Finset (Fin T),
      (walshGap q p I)^2 * ∏ t ∈ I, 1 / (fairCellCount b t : ℝ)) / 2 at hv
  rw [hsum] at hv
  exact hv

end Paper
