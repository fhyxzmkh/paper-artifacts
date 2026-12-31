import V8Math.ScreenRawLabelledModel
import V8Math.OrderBand

open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 520000

namespace V8.RealModel
noncomputable section
open Ranks

theorem splitSideSlots_law {A : Type} [MeasurableSpace A] {n : ℕ}
    (P : Measure A) [IsProbabilityMeasure P] :
    MeasurePreserving (fun w : Fin (n+n) → A => (fun i => w (ScreenReadPlan.sideSlot true i),
      fun i => w (ScreenReadPlan.sideSlot false i)))
      (Measure.pi (fun _ : Fin (n+n) => P))
      ((Measure.pi (fun _ : Fin n => P)).prod (Measure.pi (fun _ : Fin n => P))) := by
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  let D := fun _ : Fin n ⊕ Fin n => A
  let F := fun _ : Fin (n+n) => A
  have h := (measurePreserving_sumPiEquivProdPi (X := D) (fun _ => P)).comp
    (measurePreserving_piCongrLeft (α := F) (fun _ => P) e).symm
  have he : (fun w : Fin (n+n) → A =>
      (fun i => w (ScreenReadPlan.sideSlot true i),fun i => w (ScreenReadPlan.sideSlot false i))) =
      MeasurableEquiv.sumPiEquivProdPi D ∘ (MeasurableEquiv.piCongrLeft F e).symm := by
    funext w
    apply Prod.ext
    · funext i
      change w (ScreenReadPlan.sideSlot true i) = ((MeasurableEquiv.piCongrLeft F e).symm w) (Sum.inl i)
      have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := F) e
        ((MeasurableEquiv.piCongrLeft F e).symm w) (Sum.inl i)
      rw [MeasurableEquiv.apply_symm_apply] at hh
      simpa only [ScreenReadPlan.sideSlot,ite_true,e,finSumFinEquiv_apply_left] using hh
    · funext i
      change w (ScreenReadPlan.sideSlot false i) = ((MeasurableEquiv.piCongrLeft F e).symm w) (Sum.inr i)
      have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := F) e
        ((MeasurableEquiv.piCongrLeft F e).symm w) (Sum.inr i)
      rw [MeasurableEquiv.apply_symm_apply] at hh
      simpa only [ScreenReadPlan.sideSlot,Bool.false_eq_true,ite_false,e,finSumFinEquiv_apply_right] using hh
  exact he ▸ h

private theorem mark_translate_law (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℕ) (center : ℝ) :
    MeasurePreserving (fun v : ScreenGrid.TwoMarkSample r =>
      ((v.1.1-center,v.1.2-center),((fun j => v.2.1.1 j-center,v.2.1.2),
        (fun j => v.2.2.1 j-center,v.2.2.2))))
      (ScreenGrid.markedPairInput P r) (ScreenGrid.markedPairInput (centeredLaw P center) r) := by
  let Q := centeredLaw P center
  have h : MeasurePreserving (fun x : ℝ => x-center) P Q := ⟨measurable_id.sub_const _,rfl⟩
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (μ := P) h.measurable.aemeasurable).mpr inferInstance
  have hB : MeasurePreserving (fun v : ScreenGrid.MarkBlock r => (fun j => v.1 j-center,v.2))
      ((copies P r).prod uniformCoin) ((copies Q r).prod uniformCoin) :=
    (measurePreserving_pi (fun _ : Fin r => P) (fun _ => Q) (fun _ => h)).prod
      (MeasurePreserving.id uniformCoin)
  exact (h.prod h).prod (hB.prod hB)

namespace ScreenReadPlan
variable {N m : ℕ} (c : ScreenReadPlan N m)

abbrev RawMarkedSource :=
  ((c.screenSeed.space × (Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))) ×
    (Fin c.pairs → ℝ×ℝ))

def rawMarkedSourceLaw (P : Measure ℝ) : Measure c.RawMarkedSource :=
  (c.screenSeed.law.prod (Measure.pi (fun _ : Fin (c.pairs+c.pairs) => copies P (c.correctionSize-1)))).prod
    (Measure.pi (fun _ : Fin c.pairs => P.prod P))

instance rawMarkedSourceLaw_probability (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (c.rawMarkedSourceLaw P) := by
  unfold rawMarkedSourceLaw
  infer_instance

theorem rawMarkInputs_law (P : Measure ℝ) [IsProbabilityMeasure P] (center : ℝ) :
    MeasurePreserving (fun w : c.RawMarkedSource => c.rawMarkInputs center w.1.1 w.1.2 w.2)
      (c.rawMarkedSourceLaw P)
      (Measure.pi (fun _ : Fin c.pairs => ScreenGrid.markedPairInput (centeredLaw P center) (c.correctionSize-1))) := by
  let r := c.correctionSize-1
  let n := c.pairs
  let W := (copies P r).prod uniformCoin
  let E := Measure.pi (fun _ : Fin (n+n) => copies P r)
  let V := uniformSample (n+n)
  let Y := Measure.pi (fun _ : Fin n => P.prod P)
  have hp := (measurePreserving_arrowProdEquivProdArrow (Reports r) ℝ (Fin (n+n))
    (fun _ => copies P r) (fun _ => uniformCoin)).symm
  have hsplit := (splitSideSlots_law (n := n) W).comp (hp.comp (Measure.measurePreserving_swap (μ := V) (ν := E)))
  have hpack := ((MeasurePreserving.id Y).prod hsplit).comp
    (Measure.measurePreserving_swap (μ := V.prod E) (ν := Y))
  have hQ : IsProbabilityMeasure (centeredLaw P center) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P) (measurable_id.sub_const center).aemeasurable).mpr inferInstance
  have hshift := measurePreserving_pi (fun _ : Fin n => ScreenGrid.markedPairInput P r)
    (fun _ => ScreenGrid.markedPairInput (centeredLaw P center) r) (fun _ => mark_translate_law P r center)
  have h := hshift.comp ((c.rawRestoredMarkInputs_law P r).comp hpack)
  change MeasurePreserving (fun w : (Reports (n+n) × (Fin (n+n) → Reports r)) × (Fin n → ℝ×ℝ) =>
    c.rawMarkInputs center w.1.1 w.1.2 w.2) ((V.prod E).prod Y) _
  convert h using 1
  funext w i
  have hcoin (upper : Bool) (j : Fin n) :
      c.scanCoin upper j.val w.1.1 = w.1.1 (sideSlot upper j) := by
    have hj : j.val < c.pairs := j.isLt
    simp only [scanCoin,dite_eq_left hj,sideSlot]
    rfl
  simp only [rawMarkInputs,rawRankMarkBlock,Function.comp_apply,
    ScreenGrid.undoStableSort,hcoin]
  rfl

theorem rawMarkedPairs_law (P : Measure ℝ) [IsProbabilityMeasure P] (α cap center : ℝ) :
    MeasurePreserving (fun (w : c.RawMarkedSource) (i : Fin c.pairs) =>
      (c.rawSideMark α cap center w.1.1 w.1.2 w.2 true i,
        c.rawSideMark α cap center w.1.1 w.1.2 w.2 false i))
      (c.rawMarkedSourceLaw P) (Measure.pi (fun _ : Fin c.pairs =>
        ScreenGrid.markedPairOutput (centeredLaw P center) (c.correctionSize-1) α c.threshold cap)) := by
  let Q := centeredLaw P center
  let r := c.correctionSize-1
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (μ := P) (measurable_id.sub_const center).aemeasurable).mpr inferInstance
  have hm := ScreenGrid.markedPair_meas Q r α c.threshold cap
  have hMark : MeasurePreserving (ScreenGrid.markedPair r α c.threshold cap)
      (ScreenGrid.markedPairInput Q r) (ScreenGrid.markedPairOutput Q r α c.threshold cap) := ⟨hm,rfl⟩
  have hOutput : IsProbabilityMeasure (ScreenGrid.markedPairOutput Q r α c.threshold cap) :=
    (Measure.isProbabilityMeasure_map_iff (μ := ScreenGrid.markedPairInput Q r) hm.aemeasurable).mpr inferInstance
  have h := (measurePreserving_pi (fun _ : Fin c.pairs => ScreenGrid.markedPairInput Q r)
    (fun _ => ScreenGrid.markedPairOutput Q r α c.threshold cap) (fun _ => hMark)).comp (c.rawMarkInputs_law P center)
  convert h using 1
  funext w i
  exact Prod.ext (c.rawSideMark_eq_markedPair α cap center w.1.1 w.1.2 w.2 true i)
    (c.rawSideMark_eq_markedPair α cap center w.1.1 w.1.2 w.2 false i)

end ScreenReadPlan
end
end V8.RealModel

