import Paper.LowerMomentOrder

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

def AtLeastHalf (S : Finset (Fin T)) : Prop := T / 2 ≤ S.card

theorem exists_gain_median [Nonempty (Fin T)] (μ : Fin T → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    ∃ v : ℝ, 0 ≤ v ∧ (∃ i, μ i = v) ∧
      AtLeastHalf (Finset.univ.filter fun i => v ≤ μ i) ∧
      AtLeastHalf (Finset.univ.filter fun i => μ i ≤ v) := by
  classical
  let S := (Finset.univ : Finset (Fin T)).image μ
  let U := S.filter (fun b => AtLeastHalf (Finset.univ.filter fun i => b ≤ μ i))
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  let w := S.min' hS
  have hwm : w ∈ S := Finset.min'_mem _ _
  have hw (i : Fin T) : w ≤ μ i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hwu : w ∈ U := by
    apply Finset.mem_filter.mpr
    refine ⟨hwm,?_⟩
    unfold AtLeastHalf
    have hfull : (Finset.univ.filter fun i => w ≤ μ i) = Finset.univ := by
      ext i
      simp [hw i]
    rw [hfull, Finset.card_univ, Fintype.card_fin]
    exact Nat.div_le_self _ _
  let v := U.max' ⟨w,hwu⟩
  have hv := Finset.mem_filter.mp (Finset.max'_mem U ⟨w,hwu⟩)
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv.1
  have hi' : μ i = v := hi
  refine ⟨v, hi' ▸ hμ i, ⟨i,hi'⟩,hv.2,?_⟩
  by_contra hlow
  have hl := Nat.lt_of_not_ge hlow
  let H := (Finset.univ : Finset (Fin T)).filter (fun i => v < μ i)
  have hcard : ((Finset.univ : Finset (Fin T)).filter (fun i => μ i ≤ v)).card + H.card = T := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
      (fun i => μ i ≤ v)
    simpa only [not_le, Finset.card_univ, Fintype.card_fin, H] using h
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  let W := H.image μ
  have hW : W.Nonempty := hH.image _
  let z := W.min' hW
  have hzm : z ∈ W := Finset.min'_mem _ _
  obtain ⟨j,hj,hJ⟩ := Finset.mem_image.mp hzm
  have hzv : v < z := hJ ▸ (Finset.mem_filter.mp hj).2
  have huz : z ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hJ⟩,?_⟩
    have hsub : H ⊆ Finset.univ.filter (fun i => z ≤ μ i) := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le _ _
        (Finset.mem_image_of_mem _ ha)⟩
    have h := Finset.card_le_card hsub
    unfold AtLeastHalf
    omega
  exact hzv.not_ge (Finset.le_max' U z huz)

theorem exists_below_median_outside (μ : Fin T → ℝ) {v : ℝ}
    (hv : AtLeastHalf (Finset.univ.filter fun i => μ i ≤ v))
    (S : Finset (Fin T)) (hS : S.card < T / 2) :
    ∃ i : Fin T, i ∉ S ∧ μ i ≤ v := by
  classical
  by_contra! h
  have he : (Finset.univ.filter fun i => μ i ≤ v) ⊆ S := by
    intro i hi
    by_contra hI
    exact (h i hI).not_ge (Finset.mem_filter.mp hi).2
  exact (not_le_of_gt hS) (hv.trans (Finset.card_le_card he))

end Paper
