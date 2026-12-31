import V8Math.ConditionalSampler
import V8Math.ListSimulation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X T Z U V W : Type} [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {P : Measure X} {Q : Measure Z} {R : Measure W} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {t : X → T} {u : X → U} {v : X → V} {F : T × Z → U × V} {G : (T × U) × W → V}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem ConditionalSampler.forward
    (h : ConditionalSampler P t (fun x => (u x,v x)) Q F) :
    MeasurePreserving (fun p => (p.1,(F p).1)) ((P.map t).prod Q) (P.map fun x => (t x,u x)) := by
  have hx := h.transform (f := fun p => p.2.1) measurable_snd.fst
  exact ⟨measurable_fst.prodMk h.sample.fst,hx.joint.symm⟩

theorem ConditionalSampler.extend
    (h : ConditionalSampler P t (fun x => (u x,v x)) Q F)
    (hm : Measurable G)
    (hg : ∀ a, Q.map (fun z => F (a,z)) = (Q.prod R).map
      (fun p => ((F (a,p.1)).1,G ((a,(F (a,p.1)).1),p.2)))) :
    ConditionalSampler P (fun x => (t x,u x)) v R G := by
  have mt := h.observed
  have mu : Measurable u := h.value.fst
  have mv : Measurable v := h.value.snd
  let _ : IsProbabilityMeasure (P.map t) := (Measure.isProbabilityMeasure_map_iff
    mt.aemeasurable).mpr inferInstance
  refine ⟨mt.prodMk mu,mv,hm,?_⟩
  let F₁ := fun p : T × Z => ((p.1,(F p).1),(F p).2)
  let F₂ := fun p : T × Z × W =>
    ((p.1,(F (p.1,p.2.1)).1),G ((p.1,(F (p.1,p.2.1)).1),p.2.2))
  have m₁ : Measurable F₁ := (measurable_fst.prodMk h.sample.fst).prodMk h.sample.snd
  have m₂ : Measurable F₂ := by
    have hv : Measurable (fun p : T × Z × W => (p.1,(F (p.1,p.2.1)).1)) :=
      measurable_fst.prodMk (h.sample.fst.comp (measurable_fst.prodMk measurable_snd.fst))
    exact hv.prodMk (hm.comp (hv.prodMk measurable_snd.snd))
  have hj : P.map (fun x => ((t x,u x),v x)) = ((P.map t).prod Q).map F₁ := by
    let g := fun p : T × U × V => ((p.1,p.2.1),p.2.2)
    have mg : Measurable g := by unfold g;fun_prop
    have he := congrArg (Measure.map g) h.joint
    rw [Measure.map_map mg (mt.prodMk h.value),
      Measure.map_map mg (measurable_fst.prodMk h.sample)] at he
    exact he
  have hx := (h.forward.prod (MeasurePreserving.id R)).comp
      (measurePreserving_prodAssoc (P.map t) Q R).symm
  rw [hj,map_before_preserving hx (measurable_fst.prodMk hm)]
  change ((P.map t).prod Q).map F₁ = ((P.map t).prod (Q.prod R)).map F₂
  apply map_by_slices (P.map t) m₁ m₂
  intro a
  let g := fun p : U × V => ((a,p.1),p.2)
  have mg : Measurable g := by unfold g;fun_prop
  have he := congrArg (Measure.map g) (hg a)
  have mh : Measurable (fun z => F (a,z)) := h.sample.comp (measurable_const.prodMk measurable_id)
  have mk : Measurable (fun p : Z × W => (F (a,p.1)).1) := mh.fst.comp measurable_fst
  have mj : Measurable (fun p : Z × W => ((F (a,p.1)).1,G ((a,(F (a,p.1)).1),p.2))) :=
    mk.prodMk (hm.comp (((measurable_const (a := a)).prodMk mk).prodMk measurable_snd))
  rw [Measure.map_map mg mh,Measure.map_map mg mj] at he
  exact he

end
end V8.RealModel
