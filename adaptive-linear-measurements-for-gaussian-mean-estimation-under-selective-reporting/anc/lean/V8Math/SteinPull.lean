import V8Math.SteinTotal

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X Y Z : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]

theorem ConditionalView.pull {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {L : X → Y} {T : Y → Z} {f : Y → ℝ} {b : Z → ℝ}
    (hl : MeasurePreserving L P Q) (mt : Measurable T) (mf : Measurable f)
    (hf : Integrable f Q) (h : ConditionalView T Q f b) :
    ConditionalView (T ∘ L) P (f ∘ L) b := by
  have hm := mt.comp hl.measurable
  have hu : Measurable[mZ.comap (T ∘ L)] (T ∘ L) := Measurable.of_comap_le le_rfl
  have hi := integrable_condExp (m := mZ.comap T) (μ := Q) (f := f)
  have hj : Integrable (b ∘ T) Q := hi.congr h.2.symm
  refine ⟨h.1,ae_eq_condExp_of_forall_setIntegral_eq hm.comap_le
    (hl.integrable_comp_of_integrable hf)
    (fun _ _ _ => (hl.integrable_comp_of_integrable hj).integrableOn) ?_
    (h.1.comp hu).stronglyMeasurable.aestronglyMeasurable⟩
  rintro _ ⟨s,hs,rfl⟩ _
  have ht : MeasurableSet[mZ.comap T] (T ⁻¹' s) := ⟨s,hs,rfl⟩
  have he := hl.restrict_preimage (mt hs)
  exact (preserved_integral he (h.1.comp mt)).symm.trans
    ((integral_congr_ae (ae_restrict_of_ae h.2)).trans
      ((setIntegral_condExp mt.comap_le hf ht).trans (preserved_integral he mf)))

theorem fairLaw_transport {P Q : Measure X} {U V : Measure Y}
    {L : X → Y} (hp : MeasurePreserving L P U) (hq : MeasurePreserving L Q V) :
    MeasurePreserving (fun x : Bool × X => (x.1,L x.2)) (fairLaw P Q) (fairLaw U V) := by
  let H := fun x : Bool × X => (x.1,L x.2)
  have hm : Measurable H := measurable_fst.prodMk (hp.measurable.comp measurable_snd)
  refine ⟨hm,?_⟩
  rw [fairLaw,fairLaw,Measure.map_smul _ hm.aemeasurable,Measure.map_add _ _ hm,
    Measure.map_map hm (tag_meas _),Measure.map_map hm (tag_meas _),
    ← hp.map_eq,← hq.map_eq,Measure.map_map (tag_meas _) hp.measurable,
    Measure.map_map (tag_meas _) hp.measurable]
  rfl

end
end V8.RealModel
