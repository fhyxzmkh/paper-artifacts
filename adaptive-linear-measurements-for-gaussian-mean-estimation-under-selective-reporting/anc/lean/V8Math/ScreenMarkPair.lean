import V8Math.ScreenMarkOrientation

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

abbrev MarkSample (n : ℕ) := (ℝ × ℝ) × (Reports n × ℝ)

def markInputLaw (P : Measure ℝ) (n : ℕ) : Measure (MarkSample n) :=
  (P.prod P).prod ((copies P n).prod uniformCoin)

def markFirst (n : ℕ) (α c : ℝ) (v : MarkSample n) : Prop :=
  v.1.2 < v.1.1-c ∧ v.2 ∈ correctionAcceptance n α (v.1.1-c)

def swapMark {n : ℕ} (v : MarkSample n) : MarkSample n := (v.1.swap,v.2)

def markedMaximum (n : ℕ) (α c : ℝ) (v : MarkSample n) : ℝ :=
  if markFirst n α c v then v.1.1
  else if markFirst n α c (swapMark v) then v.1.2
  else 0

theorem markFirst_meas (n : ℕ) (α c : ℝ) :
    MeasurableSet {v : MarkSample n | markFirst n α c v} := by
  have m₁ : Measurable (fun v : MarkSample n => v.1.1-c) := (measurable_fst.comp measurable_fst).sub_const _
  have m₂ : Measurable (fun v : MarkSample n => v.1.2) := measurable_snd.comp measurable_fst
  have m₃ : Measurable (fun v : MarkSample n => Ranks.below v.2.1 (v.1.1-c)) :=
    Ranks.below_meas (measurable_fst.comp measurable_snd) m₁
  change MeasurableSet ({v : MarkSample n | v.1.2 < v.1.1-c} ∩
    {v : MarkSample n | v.2.2 < ScreenReadPlan.screenGate (n+1) α (Ranks.below v.2.1 (v.1.1-c))})
  refine (measurableSet_lt m₂ m₁).inter ?_
  exact measurableSet_lt (measurable_snd.comp measurable_snd)
    ((measurable_of_countable (ScreenReadPlan.screenGate (n+1) α)).comp m₃)

theorem swapMark_meas (n : ℕ) : Measurable (swapMark (n:=n)) :=
  ((measurable_snd.prodMk measurable_fst).comp measurable_fst).prodMk measurable_snd

theorem swapMark_law (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (swapMark (n:=n)) (markInputLaw P n) (markInputLaw P n) :=
  (Measure.measurePreserving_swap (μ:=P) (ν:=P)).prod (MeasurePreserving.id _)

theorem markedMaximum_meas (n : ℕ) (α c : ℝ) : Measurable (markedMaximum n α c) :=
  Measurable.ite (markFirst_meas n α c) (measurable_fst.comp measurable_fst)
    (Measurable.ite ((markFirst_meas n α c).preimage (swapMark_meas n))
      (measurable_snd.comp measurable_fst) measurable_const)

theorem first_mark_survival {P : Measure ℝ} (hP : FullCDF P) (n : ℕ) {α : ℝ}
    (hα : α ∈ Icc 0 1) (c y : ℝ) :
    (markInputLaw P n).real {v | y < v.1.1 ∧ markFirst n α c v} =
      ∫ x in Ioi y, screenRetention (n+1) α (cdf P (x-c)) ∂P := by
  let _ := hP.prob
  let W := (copies P n).prod uniformCoin
  let L : Set (MarkSample n) := {v | y < v.1.1 ∧ markFirst n α c v}
  let E : Set (ℝ × ℝ × (Reports n × ℝ)) :=
    {v | y < v.1 ∧ v.2 ∈ Iio (v.1-c) ×ˢ correctionAcceptance n α (v.1-c)}
  have hL : MeasurableSet L :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter (markFirst_meas n α c)
  have hE : MeasurableSet E := by
    change MeasurableSet ((MeasurableEquiv.prodAssoc.symm : ℝ × ℝ × (Reports n × ℝ) ≃ᵐ MarkSample n) ⁻¹' L)
    exact hL.preimage MeasurableEquiv.prodAssoc.symm.measurable
  have hEq : (markInputLaw P n).real L = (P.prod (P.prod W)).real E := by
    rw [measureReal_def,measureReal_def,← (measurePreserving_prodAssoc P P W).map_eq,
      Measure.map_apply MeasurableEquiv.prodAssoc.measurable hE]
    rfl
  change (markInputLaw P n).real L = _
  rw [hEq]
  let F : ℝ × ℝ × (Reports n × ℝ) → ℝ := E.indicator (fun _ => 1)
  have hI : Integrable F (P.prod (P.prod W)) := (integrable_const _).indicator hE
  rw [← integral_indicator_one hE]
  change (∫ z, F z ∂P.prod (P.prod W)) = _
  rw [integral_prod _ hI,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro x
  by_cases hx : y < x
  · have he (v : ℝ × (Reports n × ℝ)) : F (x,v) =
        (Iio (x-c) ×ˢ correctionAcceptance n α (x-c)).indicator (fun _ => 1) v := by
      simp [F,E,hx,Set.indicator]
    simp_rw [he]
    change (∫ v, (Iio (x-c) ×ˢ correctionAcceptance n α (x-c)).indicator (1 : ℝ × (Reports n × ℝ) → ℝ) v ∂P.prod W) = _
    rw [integral_indicator_one (measurableSet_Iio.prod (correctionAcceptance_meas _ _ _)),
      indicator_of_mem (show x ∈ Ioi y from hx)]
    exact keep_orientation_probability hP n hα (x-c)
  · have he (v : ℝ × (Reports n × ℝ)) : F (x,v) = 0 := by simp [F,E,hx]
    simp [he,indicator_of_notMem (show x ∉ Ioi y from hx)]

theorem marked_maximum_survival {P : Measure ℝ} (hP : FullCDF P) (n : ℕ) {α : ℝ}
    (hα : α ∈ Icc 0 1) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) :
    (markInputLaw P n).real {v | y < markedMaximum n α c v} =
      2*∫ x in Ioi y, screenRetention (n+1) α (cdf P (x-c)) ∂P := by
  let _ := hP.prob
  let L : Set (MarkSample n) := {v | y < v.1.1 ∧ markFirst n α c v}
  let R := swapMark ⁻¹' L
  have hL : MeasurableSet L :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter (markFirst_meas n α c)
  have hLaw := swapMark_law P n
  have hR := hL.preimage hLaw.measurable
  have he (v : MarkSample n) : markFirst n α c v → ¬ markFirst n α c (swapMark v) := by
    intro h₁ h₂
    have hA : v.1.2 < v.1.1-c := h₁.1
    have hB : v.1.1 < v.1.2-c := h₂.1
    linarith only [hA,hB,hc]
  have hD : Disjoint L R := Set.disjoint_left.mpr (fun v h₁ h₂ => he v h₁.2 h₂.2)
  have hUnion : {v | y < markedMaximum n α c v} = L ∪ R := by
    ext v
    change (y < markedMaximum n α c v) ↔
      (y < v.1.1 ∧ markFirst n α c v) ∨
        (y < v.1.2 ∧ markFirst n α c (swapMark v))
    by_cases h : markFirst n α c v
    · simp [markedMaximum,h,he v h]
    · by_cases hr : markFirst n α c (swapMark v)
      · simp [markedMaximum,h,hr]
      · simp [markedMaximum,h,hr,not_lt.mpr hy]
  have hU : (markInputLaw P n).real R=(markInputLaw P n).real L := by
    calc
      _ = (Measure.map swapMark (markInputLaw P n)).real L := by
        rw [measureReal_def,measureReal_def,Measure.map_apply hLaw.measurable hL]
      _ = _ := congrArg (fun μ => μ.real L) hLaw.map_eq
  have : IsProbabilityMeasure (markInputLaw P n) := by unfold markInputLaw; infer_instance
  rw [hUnion,measureReal_union hD hR,hU,first_mark_survival hP n hα]
  ring

end ScreenGrid
end
end V8.RealModel