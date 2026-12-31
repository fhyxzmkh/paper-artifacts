import V8Math.ConditionalView

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X T Y Z : Type} [MeasurableSpace X] [mt : MeasurableSpace T]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure X} {Q : Measure Z} {t : X → T} {y : X → Y} {F : T × Z → Y}

/-- Redraw the second variable from the first and independent noise. -/
structure ConditionalSampler (P : Measure X) (t : X → T) (y : X → Y)
    (Q : Measure Z) (F : T × Z → Y) : Prop where
  observed : Measurable t
  value : Measurable y
  sample : Measurable F
  joint : P.map (fun x => (t x,y x)) = ((P.map t).prod Q).map (fun p => (p.1,F p))

theorem ConditionalSampler.transform (h : ConditionalSampler P t y Q F) {A : Type}
    [MeasurableSpace A] {f : T × Y → A} (hf : Measurable f) :
    ConditionalSampler P t (fun x => f (t x,y x)) Q (fun p => f (p.1,F p)) := by
  have ha := h.observed.prodMk h.value
  have hb := measurable_fst.prodMk h.sample
  refine ⟨h.observed,hf.comp ha,hf.comp hb,?_⟩
  have he := congrArg (Measure.map (fun p => (p.1,f p))) h.joint
  rw [Measure.map_map (measurable_fst.prodMk hf) ha,
    Measure.map_map (measurable_fst.prodMk hf) hb] at he
  exact he

theorem ConditionalSampler.expect [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {v : X → ℝ} {G : T × Z → ℝ} (h : ConditionalSampler P t v Q G) (hi : Integrable v P) :
    ConditionalView t P v (fun a => ∫ z, G (a,z) ∂Q) := by
  let R := P.map t
  let _ : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff h.observed.aemeasurable).mpr inferInstance
  have ht : MeasurePreserving t P R := ⟨h.observed,rfl⟩
  have hm : Measurable (fun a => ∫ z, G (a,z) ∂Q) :=
    (h.sample.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable
  have ma := h.observed.prodMk h.value
  have mb := measurable_fst.prodMk h.sample
  have hg : Integrable G (R.prod Q) := by
    have hj : Integrable Prod.snd (P.map (fun x => (t x,v x))) :=
      (integrable_map_measure measurable_snd.aestronglyMeasurable ma.aemeasurable).mpr hi
    rw [h.joint] at hj
    exact (integrable_map_measure measurable_snd.aestronglyMeasurable mb.aemeasurable).mp hj
  refine ⟨hm,?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq h.observed.comap_le hi
  · exact fun _ _ _ => (ht.integrable_comp_of_integrable hg.integral_prod_left).integrableOn
  · rintro _ ⟨s,hs,rfl⟩ _
    have ha := setIntegral_prod G (μ := R) (ν := Q)
      (s := s) (t := Set.univ) hg.integrableOn
    rw [Measure.restrict_univ] at ha
    have he := congrArg (fun μ : Measure (T × ℝ) => ∫ p in s ×ˢ univ, p.2 ∂μ) h.joint
    rw [setIntegral_map (hs.prod MeasurableSet.univ) measurable_snd.aestronglyMeasurable
        ma.aemeasurable,
      setIntegral_map (hs.prod MeasurableSet.univ) measurable_snd.aestronglyMeasurable
        mb.aemeasurable] at he
    have hx : (fun x => (t x,v x)) ⁻¹' (s ×ˢ univ) = t ⁻¹' s := by ext;simp
    have hy : (fun p => (p.1,G p)) ⁻¹' (s ×ˢ univ) = s ×ˢ univ := by ext;simp
    rw [hx,hy] at he
    rw [Function.comp_def,← setIntegral_map hs hm.aestronglyMeasurable h.observed.aemeasurable]
    exact ha.symm.trans he.symm
  · have htm : Measurable[mt.comap t] t := Measurable.of_comap_le le_rfl
    exact (hm.comp htm).aestronglyMeasurable

end
end V8.RealModel
