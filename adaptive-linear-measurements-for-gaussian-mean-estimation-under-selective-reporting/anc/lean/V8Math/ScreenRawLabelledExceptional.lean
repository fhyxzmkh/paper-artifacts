import V8Math.ScreenRawLabelledLaw
import V8Math.ScreenRawLabelledTally
import V8Math.ScreenActualTailEvents
import V8Math.ScreenOpeningLaw

open MeasureTheory Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 570000

namespace V8.RealModel.ScreenReadPlan
noncomputable section
open Ranks

variable {N m : ℕ} (c : ScreenReadPlan N m)

def rawExtremePairs (center cap : ℝ) : Set (Fin c.pairs → ℝ×ℝ) :=
  {p | ∃ i, cap < |(p i).1-center| ∨ cap < |(p i).2-center|}

theorem rawExtremePairs_meas (center cap : ℝ) : MeasurableSet (c.rawExtremePairs center cap) := by
  rw [show c.rawExtremePairs center cap =
      ⋃ i : Fin c.pairs, {p | cap < |(p i).1-center|} ∪ {p | cap < |(p i).2-center|} by
    ext p
    simp [rawExtremePairs]]
  apply MeasurableSet.iUnion
  intro i
  have hL : Measurable (fun p : Fin c.pairs → ℝ×ℝ => (p i).1) := measurable_fst.comp (measurable_pi_apply i)
  have hR : Measurable (fun p : Fin c.pairs → ℝ×ℝ => (p i).2) := measurable_snd.comp (measurable_pi_apply i)
  exact (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hL.sub_const center))).union
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hR.sub_const center)))

def rawMarkedShortage (α cap center : ℝ) (upper : Bool) : Set c.RawMarkedSource :=
  {w | Ranks.upperCount (c.rawSideMark α cap center w.1.1 w.1.2 w.2 upper) 0 < c.retained}

def rawMarkedExceptional (α cap center : ℝ) : Set c.RawMarkedSource :=
  (Prod.snd ⁻¹' c.rawExtremePairs center cap) ∪
    (c.rawMarkedShortage α cap center true ∪ c.rawMarkedShortage α cap center false)

private theorem rawSideMarkSample_law (P : Measure ℝ) [IsProbabilityMeasure P] (α cap center : ℝ) (upper : Bool) :
    let Q := centeredLaw P center
    let r := c.correctionSize-1
    let W := if upper then Q else Q.map (fun x : ℝ => -x)
    MeasurePreserving (fun w : c.RawMarkedSource => c.rawSideMark α cap center w.1.1 w.1.2 w.2 upper)
      (c.rawMarkedSourceLaw P) (copies (ScreenGrid.markMarginal W r α c.threshold cap) c.pairs) := by
  let Q := centeredLaw P center
  let r := c.correctionSize-1
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (μ := P) (measurable_id.sub_const center).aemeasurable).mpr inferInstance
  have h := c.rawMarkedPairs_law P α cap center
  cases upper
  · have hReflected : IsProbabilityMeasure (Q.map fun x : ℝ => -x) :=
      (Measure.isProbabilityMeasure_map_iff (μ := Q) measurable_neg.aemeasurable).mpr hQ
    have := ScreenGrid.markMarginal_probability (Q.map fun x : ℝ => -x) r α c.threshold cap
    exact (measurePreserving_pi (fun _ : Fin c.pairs => ScreenGrid.markedPairOutput Q r α c.threshold cap)
      (fun _ => ScreenGrid.markMarginal (Q.map fun x => -x) r α c.threshold cap)
      (fun _ => ScreenGrid.markedPair_second Q r α c.threshold cap)).comp h
  · have := ScreenGrid.markMarginal_probability Q r α c.threshold cap
    exact (measurePreserving_pi (fun _ : Fin c.pairs => ScreenGrid.markedPairOutput Q r α c.threshold cap)
      (fun _ => ScreenGrid.markMarginal Q r α c.threshold cap)
      (fun _ => ScreenGrid.markedPair_first Q r α c.threshold cap)).comp h

private theorem rawMarkedShortage_eq_preimage (α cap center : ℝ) (upper : Bool) :
    c.rawMarkedShortage α cap center upper =
      (fun w : c.RawMarkedSource => c.rawSideMark α cap center w.1.1 w.1.2 w.2 upper) ⁻¹'
        {y | ScreenGrid.aboveCount y 0 < c.retained} := by
  ext w
  simp only [rawMarkedShortage,mem_ofPred_eq,mem_preimage,Ranks.upperCount_eq,ScreenGrid.aboveCount]

theorem rawMarkedShortage_meas (P : Measure ℝ) [IsProbabilityMeasure P] (α cap center : ℝ) (upper : Bool) :
    MeasurableSet (c.rawMarkedShortage α cap center upper) := by
  rw [c.rawMarkedShortage_eq_preimage]
  exact (measurableSet_lt (ScreenGrid.aboveCount_meas c.pairs 0) measurable_const).preimage
    (c.rawSideMarkSample_law P α cap center upper).measurable

theorem rawMarkedExceptional_meas (P : Measure ℝ) [IsProbabilityMeasure P] (α cap center : ℝ) :
    MeasurableSet (c.rawMarkedExceptional α cap center) :=
  ((c.rawExtremePairs_meas center cap).preimage measurable_snd).union
    ((c.rawMarkedShortage_meas P α cap center true).union (c.rawMarkedShortage_meas P α cap center false))

theorem rawCenteredExtreme_probability {P : Measure ℝ} {center : ℝ} (hP : InBand center (1/2) P) :
    (c.rawMarkedSourceLaw P).real (Prod.snd ⁻¹' c.rawExtremePairs center 8) ≤ 6*(c.pairs:ℝ)*Q 8 := by
  have _ := hP.1
  let n := c.pairs
  let Y := Measure.pi (fun _ : Fin n => P.prod P)
  have hs : MeasurePreserving (Prod.snd : c.RawMarkedSource → Fin n → ℝ×ℝ) (c.rawMarkedSourceLaw P) Y :=
    measurePreserving_snd
  have hp : MeasurePreserving (fun y : Reports (n+n) => fun i : Fin n =>
      (y (sideSlot true i),y (sideSlot false i))) (copies P (n+n)) Y :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => P) (fun _ => P)).symm.comp
      (splitSideSlots_law (n := n) P)
  have hpre : (fun y : Reports (n+n) => fun i : Fin n => (y (sideSlot true i),y (sideSlot false i))) ⁻¹'
      c.rawExtremePairs center 8 = {y | ∃ j, 8 < |y j-center|} := by
    ext y
    change (∃ i : Fin n, 8 < |y (sideSlot true i)-center| ∨ 8 < |y (sideSlot false i)-center|) ↔ _
    constructor
    · rintro ⟨i,hi|hi⟩
      · exact ⟨sideSlot true i,hi⟩
      · exact ⟨sideSlot false i,hi⟩
    · rintro ⟨j,hj⟩
      have he (i : Fin (n+n)) (hi : 8 < |y i-center|) :
          ∃ j : Fin n, 8 < |y (sideSlot true j)-center| ∨ 8 < |y (sideSlot false j)-center| := by
        revert hi
        refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i
        · exact ⟨j,Or.inl hj⟩
        · exact ⟨j,Or.inr hj⟩
      exact he j hj
  have hE := c.rawExtremePairs_meas center 8
  rw [hs.measureReal_preimage hE.nullMeasurableSet,← hp.measureReal_preimage hE.nullMeasurableSet,hpre]
  have hExtreme (d : ℕ) (hd : 2*n = d) :
      (copies P d).real {y : Reports d | ∃ j, 8 < |y j-center|} ≤ 6*(n:ℝ)*Q 8 := by
    subst d
    exact ScreenGrid.paired_large_report_probability hP n
  exact hExtreme (n+n) (two_mul n)

theorem rawMarkedExceptional_compl_iff {α cap center : ℝ} {w : c.RawMarkedSource} :
    w ∉ c.rawMarkedExceptional α cap center ↔
      (∀ i, |(w.2 i).1-center| ≤ cap ∧ |(w.2 i).2-center| ≤ cap) ∧
      c.retained ≤ Ranks.upperCount (c.rawSideMark α cap center w.1.1 w.1.2 w.2 true) 0 ∧
      c.retained ≤ Ranks.upperCount (c.rawSideMark α cap center w.1.1 w.1.2 w.2 false) 0 := by
  simp only [rawMarkedExceptional,rawMarkedShortage,rawExtremePairs,mem_union,mem_preimage,mem_ofPred_eq,
    not_or,not_exists,not_lt]

theorem rawMarkedShortage_probability (P : Measure ℝ) [IsProbabilityMeasure P] (α cap center : ℝ)
    (hcap : 0 < cap) (hn : 100 ≤ c.pairs) (hk : c.retained ≤ 28) (upper : Bool)
    (hTail : let Q := centeredLaw P center
       let W := if upper then Q else Q.map (fun x : ℝ => -x)
       100/(c.pairs:ℝ) ≤ (ScreenGrid.markMarginal W (c.correctionSize-1) α c.threshold cap).real (Ioi 0)) :
    (c.rawMarkedSourceLaw P).real (c.rawMarkedShortage α cap center upper) < Real.exp (-36) := by
  let Q := centeredLaw P center
  let W := if upper then Q else Q.map (fun x : ℝ => -x)
  let r := c.correctionSize-1
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (μ := P) (measurable_id.sub_const center).aemeasurable).mpr inferInstance
  have hW : IsProbabilityMeasure W := by
    cases upper
    · exact (Measure.isProbabilityMeasure_map_iff (μ := Q) measurable_neg.aemeasurable).mpr hQ
    · exact hQ
  have hM := ScreenGrid.markMarginal_probability W r α c.threshold cap
  have hp : MeasurePreserving (fun w : c.RawMarkedSource =>
      c.rawSideMark α cap center w.1.1 w.1.2 w.2 upper) (c.rawMarkedSourceLaw P)
      (copies (ScreenGrid.markMarginal W r α c.threshold cap) c.pairs) :=
    c.rawSideMarkSample_law P α cap center upper
  have hm := measurableSet_lt (ScreenGrid.aboveCount_meas c.pairs 0) (measurable_const (a := c.retained))
  rw [c.rawMarkedShortage_eq_preimage,hp.measureReal_preimage hm.nullMeasurableSet]
  exact ScreenGrid.iid_upper_shortage hn hk
    (ScreenGrid.markMarginal_support W r α c.threshold hcap.le) le_rfl hcap hTail

theorem rawMarkedExceptional_probability {P : Measure ℝ} {center : ℝ} (α : ℝ)
    (hP : InBand center (1/2) P) (hn : 100 ≤ c.pairs) (hk : c.retained ≤ 28)
    (hU : 100/(c.pairs:ℝ) ≤ (ScreenGrid.markMarginal (centeredLaw P center) (c.correctionSize-1)
      α c.threshold 8).real (Ioi 0))
    (hL : 100/(c.pairs:ℝ) ≤ (ScreenGrid.markMarginal ((centeredLaw P center).map (fun x : ℝ => -x))
      (c.correctionSize-1) α c.threshold 8).real (Ioi 0)) :
    (c.rawMarkedSourceLaw P).real (c.rawMarkedExceptional α 8 center) <
      6*(c.pairs:ℝ)*Q 8+2*Real.exp (-36) := by
  have _ := hP.1
  have h₁ := c.rawCenteredExtreme_probability hP
  have h₂ := c.rawMarkedShortage_probability P α 8 center (by norm_num) hn hk true hU
  have h₃ := c.rawMarkedShortage_probability P α 8 center (by norm_num) hn hk false hL
  let M := c.rawMarkedSourceLaw P
  have h₄ := measureReal_union_le (μ := M) (Prod.snd ⁻¹' c.rawExtremePairs center 8)
    (c.rawMarkedShortage α 8 center true ∪ c.rawMarkedShortage α 8 center false)
  have h₅ := measureReal_union_le (μ := M)
    (c.rawMarkedShortage α 8 center true) (c.rawMarkedShortage α 8 center false)
  change M.real (c.rawMarkedExceptional α 8 center) < _
  unfold rawMarkedExceptional
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem rawOpeningTally_ge_of_rawMarkedEnough {α cap center : ℝ}
    (hc : 0 ≤ c.threshold) (hB : 0 ≤ cap) (hr : 0 < c.correctionSize)
    (w : c.RawMarkedSource) (upper : Bool)
    (hExtreme : w.2 ∉ c.rawExtremePairs center cap)
    (hShort : w ∉ c.rawMarkedShortage α cap center upper) :
    c.retained ≤ rawOpeningTally c.threshold w.2 := by
  let p := w.2
  let σ := Tuple.sort (c.rawSortKey upper p)
  let F := c.rawSideMark α cap center w.1.1 w.1.2 p upper
  have hcap (i : Fin c.pairs) : |(p i).1-center| ≤ cap ∧ |(p i).2-center| ≤ cap := by
    exact ⟨le_of_not_gt (fun hi => hExtreme ⟨i,Or.inl hi⟩),
      le_of_not_gt (fun hi => hExtreme ⟨i,Or.inr hi⟩)⟩
  have hShort' : c.retained ≤ Ranks.upperCount F 0 := le_of_not_gt hShort
  refine hShort'.trans ?_
  rw [Ranks.upperCount_eq,rawOpeningTally]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : c.threshold < |(p i).1-(p i).2|
  · change (if 0 < F i then 1 else 0) ≤ if c.threshold < |(p i).1-(p i).2| then 1 else 0
    rw [ite_eq_left hi]
    split_ifs <;> omega
  · let j := σ.symm i
    have he : σ j = i := σ.apply_symm_apply i
    have hj' : c.rawEligible p (σ j) ≠ true := by
      simp only [he,rawEligible]
      exact fun h => hi (of_decide_eq_true h)
    have hj : ¬ j.val < (c.rawLabelledConfig w.1.1 p).opening :=
      fun hg => hj' ((c.rawSortElig_iff upper p j).mpr hg)
    have hF := c.rawSideMark_at_rank (α := α) hc hB hr w.1.1 w.1.2 p hcap upper j
    change F (σ j) = _ at hF
    rw [he,ite_eq_right hj] at hF
    change (if 0 < F i then 1 else 0) ≤ if c.threshold < |(p i).1-(p i).2| then 1 else 0
    simp only [hF,lt_self_iff_false,ite_false,hi,le_refl]

end
end V8.RealModel.ScreenReadPlan

