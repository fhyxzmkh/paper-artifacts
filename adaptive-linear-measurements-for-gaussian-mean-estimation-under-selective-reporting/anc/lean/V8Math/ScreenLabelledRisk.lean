import V8Math.ScreenRiskTransport
import V8Math.ScreenRawLabelledExceptional
import V8Math.ScreenMarkedLossBridge

open MeasureTheory Set ProbabilityTheory Real V8.RealModel.Ranks
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace V8.RealModel
noncomputable section

namespace Ranks

theorem average_negClip_nonpositive {n k : ℕ} {B : ℝ} {z : Reports n}
    (hz : ∀ i, z i ∈ Icc (-B) 0) :
    average k (negClip B) z = -average k id z := by
  unfold average
  rw [← neg_div]
  congr 1
  unfold total
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh := hz (Tuple.sort z i)
  have he : negClip B (order i z) = -(order i z) := negClip_eq hh
  rw [he,mul_neg]
  rfl

end Ranks

namespace ScreenReadPlan
variable {N m : ℕ} (c : ScreenReadPlan N m)

def rawMarkReorder (z : c.RawBlockData) : c.RawMarkedSource := ((z.1.1,z.2),z.1.2)

theorem rawMarkReorder_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    let D := c.screenSeed.law.prod (c.pairReportLaw P)
    let B := copies (copies P (c.correctionSize-1)) (c.pairs+c.pairs)
    MeasurePreserving c.rawMarkReorder (D.prod B) (c.rawMarkedSourceLaw P) := by
  let S := c.screenSeed.law
  let A := c.pairReportLaw P
  let B := copies (copies P (c.correctionSize-1)) (c.pairs+c.pairs)
  have h1 := measurePreserving_prodAssoc S A B
  have h2 := (MeasurePreserving.id S).prod (Measure.measurePreserving_swap (μ:=A) (ν:=B))
  have h3 := (measurePreserving_prodAssoc S B A).symm
  exact h3.comp (h2.comp h1)

def rawRankMarks (α center : ℝ) (w : c.RawMarkedSource) (i : Fin c.pairs) : ℝ×ℝ :=
  (-c.rawSideMark α 8 center w.1.1 w.1.2 w.2 true i,
    -c.rawSideMark α 8 center w.1.1 w.1.2 w.2 false i)

theorem rawRankMarks_law (P : Measure ℝ) [IsProbabilityMeasure P] (α center : ℝ) :
    MeasurePreserving (c.rawRankMarks α center) (c.rawMarkedSourceLaw P)
      (copies (ScreenGrid.markedRankInput (centeredLaw P center) c.correctionSize α c.threshold 8) c.pairs) := by
  let Y := centeredLaw P center
  let _ : IsProbabilityMeasure Y :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.sub_const center).aemeasurable).mpr inferInstance
  let Q := ScreenGrid.markedPairOutput Y (c.correctionSize-1) α c.threshold 8
  let _ : IsProbabilityMeasure (ScreenGrid.markedRankInput Y c.correctionSize α c.threshold 8) :=
    ScreenGrid.markedRankInput_probability Y c.correctionSize α c.threshold 8
  have hn : MeasurePreserving ScreenGrid.negatedPair Q
      (ScreenGrid.markedRankInput (centeredLaw P center) c.correctionSize α c.threshold 8) :=
    ⟨ScreenGrid.negatedPair_meas,rfl⟩
  exact (measurePreserving_pi (fun _ : Fin c.pairs => Q) _ (fun _ => hn)).comp
    (c.rawMarkedPairs_law P α 8 center)

def markedLoss (c : ScreenReadPlan N m) (z : Fin c.pairs → ℝ×ℝ) : ℝ :=
  ((Ranks.average c.retained (Ranks.negClip 8) (Ranks.firstOf z)-
    Ranks.average c.retained (Ranks.negClip 8) (Ranks.secondOf z))/2)^2

theorem markedLoss_meas : Measurable c.markedLoss := by
  have h₁ : Measurable (Ranks.firstOf (n:=c.pairs)) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have h₂ : Measurable (Ranks.secondOf (n:=c.pairs)) :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have hF := (Ranks.average_meas c.pairs c.retained (Ranks.negClip_antitone 8).measurable).comp h₁
  have hG := (Ranks.average_meas c.pairs c.retained (Ranks.negClip_antitone 8).measurable).comp h₂
  exact ((hF.sub hG).div_const 2).pow_const 2

theorem markedLoss_mem (z : Fin c.pairs → ℝ×ℝ) : c.markedLoss z ∈ Icc 0 16 := by
  have hRange (x : ℝ) : Ranks.negClip 8 x ∈ Icc 0 8 :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hf := ScreenGrid.rankAverage_mem (n:=c.pairs) (k:=c.retained) (by norm_num) hRange (Ranks.firstOf z)
  have hg := ScreenGrid.rankAverage_mem (n:=c.pairs) (k:=c.retained) (by norm_num) hRange (Ranks.secondOf z)
  refine ⟨sq_nonneg _,?_⟩
  let a := Ranks.average c.retained (Ranks.negClip 8) (Ranks.firstOf z)
  let b := Ranks.average c.retained (Ranks.negClip 8) (Ranks.secondOf z)
  change ((a-b)/2)^2 ≤ 16
  have hf' : a ∈ Icc 0 8 := hf
  have hg' : b ∈ Icc 0 8 := hg
  have h : |(a-b)/2| ≤ 4 := abs_le.mpr ⟨by linarith only [hf'.1,hg'.2],by linarith only [hf'.2,hg'.1]⟩
  exact (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num))

def rawLabelledLoss (α center : ℝ) (w : c.RawMarkedSource) : ℝ :=
  c.tallyLoss center ((w.1.1,w.2),c.rawLabelledTally α w.1.1 w.1.2 w.2)

theorem rawLabelledLoss_meas (α center : ℝ) : Measurable (c.rawLabelledLoss α center) := by
  have hm : Measurable (fun w : c.RawMarkedSource => c.labelledTallyData α ((w.1.1,w.2),w.1.2)) :=
    (c.labelledTallyData_meas α).comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  exact (c.tallyLoss_meas center).comp hm

theorem rawLabelledLoss_le_marked {α center : ℝ} (hα : α ∈ Icc 0 1)
    (hμ : center ∈ Icc (-1:ℝ) 1) (hc : 0 ≤ c.threshold)
    (hr : 0 < c.correctionSize) (hk : 0 < c.retained) {w : c.RawMarkedSource}
    (hw : w ∉ c.rawMarkedExceptional α 8 center) :
    c.rawLabelledLoss α center w ≤ c.markedLoss (c.rawRankMarks α center w) := by
  obtain ⟨hx,hu,hl⟩ := c.rawMarkedExceptional_compl_iff.mp hw
  obtain ⟨ha,hb,hmid⟩ := c.rawLabelledTally_eq_markedMidpoint hα hc (by norm_num : 0 ≤ (8:ℝ)) hr hk
    w.1.1 w.1.2 w.2 hx hu hl
  have hE : w.2 ∉ c.rawExtremePairs center 8 := by
    rintro ⟨i,hi|hi⟩
    · exact (not_lt.mpr (hx i).1) hi
    · exact (not_lt.mpr (hx i).2) hi
  have hShort : w ∉ c.rawMarkedShortage α 8 center true := not_lt.mpr hu
  have hO := c.rawOpeningTally_ge_of_rawMarkedEnough hc (by norm_num : 0 ≤ (8:ℝ)) hr w true hE hShort
  unfold rawLabelledLoss tallyLoss tallyAction markedLoss
  simp only [ha,hb,not_lt.mpr hO,ne_eq,not_true_eq_false,or_false,ite_false]
  apply (clipLocation_sq hμ _).trans_eq
  rw [hmid]
  have hm (upper : Bool) (i : Fin c.pairs) :
      -(c.rawSideMark α 8 center w.1.1 w.1.2 w.2 upper i) ∈ Icc (-8:ℝ) 0 := by
    have h := ScreenGrid.boundedMark_range (B:=8) (by norm_num)
      (ScreenGrid.markedMaximum (c.correctionSize-1) α c.threshold
        (c.rawMarkSideInput center w.1.1 w.1.2 w.2 upper i))
    exact ⟨neg_le_neg h.2,neg_nonpos.mpr h.1⟩
  let a : Reports c.pairs := fun i => -(c.rawSideMark α 8 center w.1.1 w.1.2 w.2 true i)
  let b : Reports c.pairs := fun i => -(c.rawSideMark α 8 center w.1.1 w.1.2 w.2 false i)
  change ((-Ranks.average c.retained id a+Ranks.average c.retained id b)/2)^2 =
    ((Ranks.average c.retained (Ranks.negClip 8) a-Ranks.average c.retained (Ranks.negClip 8) b)/2)^2
  have ha' := Ranks.average_negClip_nonpositive (k:=c.retained) (z:=a) (hm true)
  have hb' := Ranks.average_negClip_nonpositive (k:=c.retained) (z:=b) (hm false)
  rw [ha',hb',sub_neg_eq_add]

theorem rawLabelledRisk_le_marked (P : Measure ℝ) [IsProbabilityMeasure P] {α center : ℝ}
    (hα : α ∈ Icc 0 1) (hμ : center ∈ Icc (-1:ℝ) 1) (hc : 0 ≤ c.threshold)
    (hr : 0 < c.correctionSize) (hk : 0 < c.retained) :
    (∫ w, c.rawLabelledLoss α center w ∂c.rawMarkedSourceLaw P) ≤
      (∫ z, c.markedLoss z ∂copies (ScreenGrid.markedRankInput (centeredLaw P center)
        c.correctionSize α c.threshold 8) c.pairs) +
      4*(c.rawMarkedSourceLaw P).real (c.rawMarkedExceptional α 8 center) := by
  let M := c.rawMarkedSourceLaw P
  let f := c.rawLabelledLoss α center
  let g := c.markedLoss ∘ c.rawRankMarks α center
  have hMap := c.rawRankMarks_law P α center
  have hf := c.rawLabelledLoss_meas α center
  have hg : Measurable g := c.markedLoss_meas.comp hMap.measurable
  have hF (w : c.RawMarkedSource) : f w ∈ Icc 0 4 := c.tallyLoss_mem center hμ _
  have iF : Integrable f M := Integrable.of_mem_Icc 0 4 hf.aemeasurable (ae_of_all _ hF)
  have iG : Integrable g M := Integrable.of_mem_Icc 0 16 hg.aemeasurable
    (ae_of_all _ fun w => c.markedLoss_mem _)
  have h := ScreenGrid.loss_with_exception iF iG (fun w => (c.markedLoss_mem _).1)
    (c.rawMarkedExceptional_meas P α 8 center) (fun w hw => c.rawLabelledLoss_le_marked hα hμ hc hr hk hw)
    (fun w _ => (hF w).2)
  rw [preserved_integral hMap c.markedLoss_meas] 
  exact h

end ScreenReadPlan
end
end V8.RealModel