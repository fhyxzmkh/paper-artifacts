import Paper.Rainbow

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T j : ℕ}

def colorClass (c : Fin T → Fin j) (d : Fin j) : Finset (Fin T) :=
  Finset.univ.filter (fun t => c t = d)

@[simp] theorem mem_colorClass (c : Fin T → Fin j) (d : Fin j) (t : Fin T) :
    t ∈ colorClass c d ↔ c t = d := by simp [colorClass]

private abbrev RainbowSets (c : Fin T → Fin j) :=
  {I : Finset (Fin T) // I.card = j ∧ Rainbow c I}

private def sectionCoordinate {c : Fin T → Fin j} (f : ∀ d : Fin j, colorClass c d) (d : Fin j) : Fin T :=
  (f d).val

private theorem sectionCoordinate_injective {c : Fin T → Fin j}
    (f : ∀ d : Fin j, colorClass c d) : Function.Injective (sectionCoordinate f) := by
  intro d e h
  rw [← (mem_colorClass c d _).1 (f d).property, ← (mem_colorClass c e _).1 (f e).property]
  exact congrArg c h

private noncomputable def sectionRainbow {c : Fin T → Fin j}
    (f : ∀ d : Fin j, colorClass c d) : RainbowSets c :=
  ⟨Finset.univ.image (sectionCoordinate f), by
    constructor
    · rw [Finset.card_image_of_injective _ (sectionCoordinate_injective f), Finset.card_univ,
        Fintype.card_fin]
    · intro x y h
      obtain ⟨d,_,hd⟩ := Finset.mem_image.mp x.property
      obtain ⟨e,_,he⟩ := Finset.mem_image.mp y.property
      have hp : d = e := by
        rw [← (mem_colorClass c d _).1 (f d).property, ← (mem_colorClass c e _).1 (f e).property]
        change c (sectionCoordinate f d) = c (sectionCoordinate f e)
        rw [hd,he]
        exact h
      exact Subtype.ext (hd.symm.trans (hp ▸ he))⟩

private noncomputable def rainbowClassEquiv {c : Fin T → Fin j} (I : RainbowSets c) :
    I.val ≃ Fin j :=
  Equiv.ofBijective (fun x : I.val => c x.val)
    ⟨I.property.2, I.property.2.surjective_of_finite (Fintype.equivOfCardEq (by simp [I.property.1]))⟩

private noncomputable def rainbowSection {c : Fin T → Fin j} (I : RainbowSets c)
    (d : Fin j) : colorClass c d :=
  ⟨((rainbowClassEquiv I).symm d).val, (mem_colorClass c d _).2
    (Equiv.apply_symm_apply (rainbowClassEquiv I) d)⟩

private noncomputable def sectionsEquivRainbow (c : Fin T → Fin j) :
    (∀ d : Fin j, colorClass c d) ≃ RainbowSets c where
  toFun := sectionRainbow
  invFun := rainbowSection
  left_inv f := by
    funext d
    apply Subtype.ext
    let I := sectionRainbow f
    have hh : sectionCoordinate f d ∈ I.val := Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩
    have he : (rainbowClassEquiv I) ⟨sectionCoordinate f d, hh⟩ = d :=
      (mem_colorClass c d _).mp (f d).property
    change ((rainbowClassEquiv I).symm d).val = sectionCoordinate f d
    exact congrArg (fun t : I.val => t.val) ((rainbowClassEquiv I).symm_apply_eq.2 he.symm)
  right_inv I := by
    apply Subtype.ext
    ext t
    change t ∈ Finset.univ.image (sectionCoordinate (rainbowSection I)) ↔ t ∈ I.val
    constructor
    · intro ht
      obtain ⟨d,_,hd⟩ := Finset.mem_image.mp ht
      rw [← hd]
      exact ((rainbowClassEquiv I).symm d).property
    · intro ht
      refine Finset.mem_image.mpr ⟨c t,Finset.mem_univ _,?_⟩
      exact congrArg Subtype.val ((rainbowClassEquiv I).symm_apply_apply ⟨t,ht⟩)

open scoped Classical in
/-- Choosing one coordinate from each color is the same finite sum as choosing
a size-j rainbow set, with no multiplicity. -/
theorem colorClass_prod_sum_eq_rainbow (c : Fin T → Fin j) (a : Fin T → ℝ) :
    (∏ d : Fin j, ∑ t ∈ colorClass c d, a t) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j),
        if Rainbow c I then ∏ t ∈ I, a t else 0 := by
  classical
  calc
    _ = ∏ d : Fin j, ∑ t : colorClass c d, a t.val := by
      apply Finset.prod_congr rfl
      intro d _
      exact (Finset.sum_coe_sort (colorClass c d) a).symm
    _ = ∑ f : (∀ d : Fin j, colorClass c d), ∏ d, a (sectionCoordinate f d) :=
      Fintype.prod_sum (fun d (t : colorClass c d) => a t.val)
    _ = ∑ I : RainbowSets c, ∏ t ∈ I.val, a t :=
      Fintype.sum_equiv (sectionsEquivRainbow c) _ _ (fun f => by
        change _ = ∏ t ∈ Finset.univ.image (sectionCoordinate f), a t
        rw [Finset.prod_image (sectionCoordinate_injective f).injOn])
    _ = _ := by
      let B := (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j ∧ Rainbow c I)
      let e : RainbowSets c ≃ B :=
        { toFun := fun I => ⟨I.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.property⟩⟩
          invFun := fun I => ⟨I.val, (Finset.mem_filter.mp I.property).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e (fun I : RainbowSets c => ∏ t ∈ I.val, a t)
        (fun I : B => ∏ t ∈ I.val, a t) (fun _ => rfl)]
      rw [Finset.sum_coe_sort B (fun I : Finset (Fin T) => ∏ t ∈ I, a t), ← Finset.sum_filter]
      congr 1
      ext I
      simp [B]

end Paper

