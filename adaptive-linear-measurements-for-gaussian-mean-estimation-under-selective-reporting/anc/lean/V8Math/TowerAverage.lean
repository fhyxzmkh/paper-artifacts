import V8Math.ConditionalSampler

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X T Y Z W : Type} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W]
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Z} [IsProbabilityMeasure Q]
    {t : X → T} {y : X → Y} {F : T × Z → Y}

theorem ConditionalSampler.average (h : ConditionalSampler P t y Q F)
    {g : T × Y → ℝ} (mg : Measurable g) (hi : Integrable (fun x => g (t x,y x)) P) :
    let G := fun a => ∫ z, g (a,F (a,z)) ∂Q
    Measurable G ∧ Integrable (fun x => G (t x)) P ∧
    (∫ x, g (t x,y x) ∂P) = ∫ x, G (t x) ∂P := by
  have he := (h.transform mg).expect hi
  exact ⟨he.1,integrable_condExp.congr he.2.symm,
    ((integral_congr_ae he.2).trans (integral_condExp h.observed.comap_le)).symm⟩

theorem ConditionalSampler.tower (h : ConditionalSampler P t y Q F)
    {V : Type} [MeasurableSpace V] {R : Measure W} [IsProbabilityMeasure R]
    {v : X → V} {H : (T × Y) × W → V}
    (h' : ConditionalSampler P (fun x => (t x,y x)) v R H)
    {g : (T × Y) × V → ℝ} (mg : Measurable g)
    (hi : Integrable (fun x => g ((t x,y x),v x)) P) :
    let G := fun a => ∫ z, ∫ w, g ((a,F (a,z)),H ((a,F (a,z)),w)) ∂R ∂Q
    Measurable G ∧ Integrable (fun x => G (t x)) P ∧
    (∫ x, g ((t x,y x),v x) ∂P) = ∫ x, G (t x) ∂P := by
  obtain ⟨mm,hm,he⟩ := h'.average mg hi
  obtain ⟨mn,hn,hg⟩ := h.average mm hm
  exact ⟨mn,hn,he.trans hg⟩

end
end V8.RealModel
