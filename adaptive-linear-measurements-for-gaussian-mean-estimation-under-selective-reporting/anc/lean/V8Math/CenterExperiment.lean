import V8Math.CenterTailCost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]

theorem centerObserve_meas (I : Type) (τ : ℝ) : Measurable (centerObserve (I := I) τ) :=
  Measurable.of_eval (fun i => ((measurable_pi_apply i).comp measurable_fst).add
    (measurable_snd.const_mul _))

def addCenter (I : Type) (t : ℝ) (x : I → ℝ) (i : I) := x i+t

theorem addCenter_meas (I : Type) (t : ℝ) : Measurable (addCenter I t) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).add_const _

theorem addCenter_preserving (I : Type) [Fintype I] (P : Measure ℝ)
    [IsProbabilityMeasure P] (t : ℝ) :
    MeasurePreserving (addCenter I t) (repetitions I P) (repetitions I (P.map (fun x => x+t))) := by
  let _ : IsProbabilityMeasure (P.map (fun x => x+t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id'.add_const t).aemeasurable).mpr inferInstance
  refine ⟨addCenter_meas _ _,?_⟩
  exact Measure.pi_map_pi (X := fun _ : I => ℝ) (Y := fun _ : I => ℝ)
    (μ := fun _ => P) (f := fun _ y => y+t) (fun _ => (measurable_id'.add_const _).aemeasurable)

def centerTrial (seed : QuerySeed) (d : LinearPlan I K seed.space) (a τ : ℝ)
    (p : (seed.space × (I → ℝ)) × ℝ) :=
  (planOutput d (p.1.1,centerObserve τ (p.1.2,p.2))-(a+τ*p.2))^2

theorem centerTrial_meas (seed : QuerySeed) (d : LinearPlan I K seed.space) (a τ : ℝ) :
    Measurable (centerTrial seed d a τ) :=
  (((planOutput_meas d).comp (measurable_fst.fst.prodMk
    ((centerObserve_meas I τ).comp (measurable_fst.snd.prodMk measurable_snd)))).sub
      ((measurable_snd.const_mul τ).const_add a)).pow_const _

theorem centerTrial_int (seed : QuerySeed) (d : LinearPlan I K seed.space)
    (P : Measure ℝ) [IsProbabilityMeasure P] (a τ : ℝ) :
    Integrable (centerTrial seed d a τ) ((planLaw I seed P).prod standardG) := by
  have hi : Integrable (fun p => centerEnvelope a τ p.2) ((planLaw I seed P).prod standardG) :=
    measurePreserving_snd.integrable_comp_of_integrable (centerEnvelope_int _ _)
  apply hi.mono' (centerTrial_meas seed d a τ).aestronglyMeasurable
  filter_upwards with p
  rw [centerTrial,Real.norm_of_nonneg (sq_nonneg _)]
  exact centerEnvelope_bound (clipLocation_mem _) _ _ _

theorem centerTrial_eq (seed : QuerySeed) (d : LinearPlan I K seed.space)
    (P : Measure ℝ) [IsProbabilityMeasure P] (a τ z : ℝ) :
    (∫ w, centerTrial seed d a τ (w,z) ∂planLaw I seed P) =
    ∫ w, (planOutput d w-(a+τ*z))^2 ∂planLaw I seed (P.map (fun x => x+τ*z)) := by
  have hm : Measurable (fun w => (planOutput d w-(a+τ*z))^2) :=
    ((planOutput_meas d).sub_const _).pow_const _
  have ht := (MeasurePreserving.id seed.law).prod (addCenter_preserving I P (τ*z))
  exact (preserved_integral ht hm).symm

end
end V8.RealModel
