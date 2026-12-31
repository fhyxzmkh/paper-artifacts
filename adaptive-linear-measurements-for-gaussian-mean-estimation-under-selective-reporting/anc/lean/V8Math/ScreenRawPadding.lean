import V8Math.ScreenRawUnlimited

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

def appendBlocks {a b : ℕ} {A : Type} (x : (Fin a → A) × (Fin b → A)) :
    Fin (a+b) → A := Fin.addCases x.1 x.2

theorem appendBlocks_law {a b : ℕ} {A : Type} [MeasurableSpace A] (P : Measure A)
    [IsProbabilityMeasure P] :
    MeasurePreserving (appendBlocks (a:=a) (b:=b)) ((copies P a).prod (copies P b)) (copies P (a+b)) := by
  let f : (Fin a ⊕ Fin b) ≃ Fin (a+b) := finSumFinEquiv
  have h := (measurePreserving_piCongrLeft (α:=fun _ : Fin (a+b) => A) (fun _ => P) f).comp
    (measurePreserving_sumPiEquivProdPi_symm (X:=fun _ : Fin a ⊕ Fin b => A) (fun _ => P))
  have he : (fun x : (Fin a → A) × (Fin b → A) =>
      MeasurableEquiv.piCongrLeft (fun _ : Fin (a+b) => A) f
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => A)).symm x)) =
      appendBlocks := by
    funext x i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have hJ : f (Sum.inl j) = Fin.castAdd b j := rfl
      rw [← hJ,MeasurableEquiv.piCongrLeft_apply_apply,hJ,appendBlocks,Fin.addCases_left]
      rw [MeasurableEquiv.coe_sumPiEquivProdPi_symm]
      cases x
      rfl
    · intro j
      have hJ : f (Sum.inr j) = Fin.natAdd a j := rfl
      rw [← hJ,MeasurableEquiv.piCongrLeft_apply_apply,hJ,appendBlocks,Fin.addCases_right]
      rw [MeasurableEquiv.coe_sumPiEquivProdPi_symm]
      cases x
      rfl
  rw [← he]
  exact h

def padBlocks {a b : ℕ} {A : Type} (h : a ≤ b) (x : (Fin a → A) × (Fin (b-a) → A)) :
    Fin b → A :=
  fun j => appendBlocks x (Fin.cast (Nat.add_sub_of_le h).symm j)

theorem padBlocks_law {a b : ℕ} {A : Type} [MeasurableSpace A] (h : a ≤ b)
    (P : Measure A) [IsProbabilityMeasure P] :
    MeasurePreserving (padBlocks h) ((copies P a).prod (copies P (b-a))) (copies P b) := by
  have hh : a+(b-a)=b := Nat.add_sub_of_le h
  have hE := measurePreserving_piCongrLeft (α:=fun _ : Fin b => A) (fun _ => P) (finCongr hh)
  exact hE.comp (appendBlocks_law P)

theorem blockPrefix_padBlocks {a b : ℕ} {A : Type} (h : a ≤ b)
    (x : (Fin a → A) × (Fin (b-a) → A)) :
    blockPrefix h (padBlocks h x) = x.1 := by
  funext j
  unfold blockPrefix padBlocks appendBlocks
  have he : Fin.cast (Nat.add_sub_of_le h).symm (Fin.castLE h j) = Fin.castAdd (b-a) j :=
    Fin.ext rfl
  rw [he,Fin.addCases_left]

variable {N m : ℕ} (c : ScreenReadPlan N m)

def paddedScanData (h : 28 ≤ c.pairs+c.pairs)
    (w : (c.screenSeed.space × Reports N) ×
      (Fin (c.pairs+c.pairs-28) → Reports (c.correctionSize-1))) :
    (c.screenSeed.space × (Fin c.pairs → ℝ × ℝ)) ×
      (Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1)) :=
  ((w.1.1,c.pairReports w.1.2),padBlocks h (c.correctionBlocks w.1.2,w.2))

theorem paddedScanData_law (h : 28 ≤ c.pairs+c.pairs)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    let A := copies P (c.correctionSize-1)
    let Y := c.screenSeed.law.prod (copies P N)
    let Z := c.screenSeed.law.prod (c.pairReportLaw P)
    MeasurePreserving (c.paddedScanData h)
      (Y.prod (copies A (c.pairs+c.pairs-28))) (Z.prod (copies A (c.pairs+c.pairs))) := by
  let S := c.screenSeed.law
  let B := c.pairReportLaw P
  let A := copies P (c.correctionSize-1)
  let C := copies A 28
  let D := copies A (c.pairs+c.pairs-28)
  have h1 := (c.seededReportExtraction_law S P).prod (MeasurePreserving.id D)
  have h2 := measurePreserving_prodAssoc S (B.prod C) D
  have h3 := (MeasurePreserving.id S).prod (measurePreserving_prodAssoc B C D)
  have h4 := (measurePreserving_prodAssoc S B (C.prod D)).symm
  have h5 := (MeasurePreserving.id (S.prod B)).prod (padBlocks_law h A)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

end
end V8.RealModel.ScreenReadPlan