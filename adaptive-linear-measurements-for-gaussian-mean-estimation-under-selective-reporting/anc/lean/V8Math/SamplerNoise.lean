import V8Math.SuccessiveSampler

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X T Y Z W : Type} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {P : Measure X} {Q : Measure Z}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {R : Measure W} [IsProbabilityMeasure R]
    {t : X → T} {y : X → Y} {F : T × Z → Y}

theorem ConditionalSampler.indep (h : ConditionalSampler P t y Q F)
    (S : Measure W) [IsProbabilityMeasure S] :
    ConditionalSampler (P.prod S) (fun p => t p.1) (fun p => (y p.1,p.2))
      (Q.prod S) (fun p => (F (p.1,p.2.1),p.2.2)) := by
  have ht := h.observed
  let _ : IsProbabilityMeasure (P.map t) :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have hf : Measurable (fun p : T × Z × W => (F (p.1,p.2.1),p.2.2)) :=
    (h.sample.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  refine ⟨ht.comp measurable_fst,(h.value.comp measurable_fst).prodMk measurable_snd,hf,?_⟩
  have he := congrArg (fun μ : Measure (T × Y) => μ.prod S) h.joint
  have m₁ := ht.prodMk h.value
  have m₂ := measurable_fst.prodMk h.sample
  have aux {A : Type} [MeasurableSpace A] (μ : Measure A) {f : A → T × Y} (mf : Measurable f) :
      (μ.map f).prod S = (μ.prod S).map (Prod.map f id) := by
    rw [← Measure.map_prod_map μ S mf measurable_id,Measure.map_id]
  rw [aux _ m₁,aux _ m₂] at he
  let e : (T × Y) × W ≃ᵐ T × Y × W := MeasurableEquiv.prodAssoc
  have hx := congrArg (Measure.map e) he
  rw [Measure.map_map e.measurable (m₁.prodMap measurable_id),
    Measure.map_map e.measurable (m₂.prodMap measurable_id)] at hx
  have heq : (P.prod S).map (fun p => t p.1) = P.map t :=
    (map_before_preserving measurePreserving_fst ht).symm
  rw [heq,map_before_preserving (measurePreserving_prodAssoc (P.map t) Q S)
    (measurable_fst.prodMk hf)]
  exact hx

omit [IsProbabilityMeasure Q] in
theorem ConditionalSampler.reparam (h : ConditionalSampler P t y Q F)
    {g : W → Z} (hg : MeasurePreserving g R Q) :
    ConditionalSampler P t y R (fun p => F (p.1,g p.2)) := by
  let _ : IsProbabilityMeasure (P.map t) :=
    (Measure.isProbabilityMeasure_map_iff h.observed.aemeasurable).mpr inferInstance
  refine ⟨h.observed,h.value,h.sample.comp (measurable_fst.prodMk (hg.measurable.comp measurable_snd)),?_⟩
  exact h.joint.trans (map_before_preserving ((MeasurePreserving.id (P.map t)).prod hg)
    (measurable_fst.prodMk h.sample))

end
end V8.RealModel
