import V8Math.NormalizeAxis

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace V8.RealModel
noncomputable section

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {P : Measure X} {Q : Measure Y} {R : Measure Z}

theorem keep_transition [SFinite Q] [SFinite R] {F : X × Y → Z} (hm : Measurable F)
    (hf : ∀ x, MeasurePreserving (fun y => F (x,y)) Q R) :
    MeasurePreserving (fun p => (p.1,F p)) (P.prod Q) (P.prod R) := by
  have mg : Measurable (fun p => (p.1,F p)) := measurable_fst.prodMk hm
  refine ⟨mg,?_⟩
  ext s hs
  rw [Measure.map_apply mg hs,Measure.prod_apply (mg hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro x
  have he := (hf x).measure_preimage (hs.preimage (measurable_const (a := x) |>.prodMk
    (measurable_id (α := Z)))).nullMeasurableSet
  exact he

theorem preserved_cancel {f : X → Y} {g : Y → Z} (hf : MeasurePreserving f P Q)
    (hg : Measurable g) (hc : MeasurePreserving (g ∘ f) P R) : MeasurePreserving g Q R := by
  refine ⟨hg,?_⟩
  rw [← hf.map_eq,Measure.map_map hg hf.measurable,hc.map_eq]

variable {I : Type} [Fintype I]

theorem exchangeAxis_meas :
    Measurable (fun p : (I → ℝ) × (I → ℝ) × (I → ℝ) => exchangeAxis p.1 p.2) := by
  have hv : Measurable (fun p : (I → ℝ) × (I → ℝ) × (I → ℝ) => axisOf p.1) :=
    axisOf_meas.comp measurable_fst
  have ht : Measurable (fun p : (I → ℝ) × (I → ℝ) × (I → ℝ) =>
      rowRead (axisOf p.1) p.2.2) := by
    unfold rowRead
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_pi_apply i).comp hv).mul ((measurable_pi_apply i).comp measurable_snd.snd)
  exact (removeAxis_meas.comp (hv.prodMk measurable_snd.fst)).add (ht.smul hv)

theorem exchangeAxis_dep {b : X → I → ℝ} (hb : Measurable b) :
    MeasurePreserving (fun p => (p.1,exchangeAxis (b p.1) p.2))
      (P.prod ((gaussianRows I).prod (gaussianRows I))) (P.prod (gaussianRows I)) := by
  have ha : Measurable (fun p : X × (I → ℝ) × (I → ℝ) => (b p.1,p.2)) :=
    (hb.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun p : X × (I → ℝ) × (I → ℝ) => exchangeAxis (b p.1) p.2) := by
    simpa only [Function.comp_def] using exchangeAxis_meas.comp ha
  exact keep_transition hm (fun x => exchangeAxis_law (b x))

end
end V8.RealModel
