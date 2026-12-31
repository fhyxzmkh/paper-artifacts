import V8Math.SignMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι]

def signSample (ι : Type) [Fintype ι] (t : ℝ) :=
  Measure.pi (fun _ : ι => signSignal t)

theorem signSample_prob (ι : Type) [Fintype ι] {t : ℝ} (ht : |t| ≤ 1) :
    IsProbabilityMeasure (signSample ι t) := by
  let _ := (signSignal_inBand ht le_rfl).1
  unfold signSample
  infer_instance

def commonShift (z : ℝ) (x : ι → ℝ) (i : ι) := x i + z/10

omit [Fintype ι] in
theorem commonShift_meas (z : ℝ) : Measurable (commonShift (ι := ι) z) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).add_const _

theorem signSample_translate {t : ℝ} (ht : |t| ≤ 1) (z : ℝ) :
    (signSample ι t).map (commonShift z) = Measure.pi (fun _ : ι => signReport t z) := by
  let _ : IsProbabilityMeasure ((signSignal t).map (fun y => y+z/10)) :=
    (signReport_inBand ht le_rfl z).1
  exact Measure.pi_map_pi (X := fun _ : ι => ℝ) (Y := fun _ : ι => ℝ)
    (μ := fun _ => signSignal t) (f := fun _ y => y+z/10)
    (fun _ => (measurable_id.add_const _).aemeasurable)

theorem planLaw_translate (seed : QuerySeed) {t : ℝ} (ht : |t| ≤ 1) (z : ℝ) :
    (seed.law.prod (signSample ι t)).map (Prod.map id (commonShift z)) =
      planLaw ι seed (signReport t z) := by
  let _ := signSample_prob ι ht
  rw [← Measure.map_prod_map _ _ measurable_id (commonShift_meas z),
    Measure.map_id,signSample_translate ht]
  rfl

def signMSE (t : ℝ) (δ : (ι → ℝ) → ℝ) (z : ℝ) :=
  ∫ x, (δ (commonShift z x) - priorLocation (t*capBiasUnit) z)^2 ∂signSample ι t

def signRisk (t : ℝ) (δ : (ι → ℝ) → ℝ) :=
  ∫ z, signMSE t δ z ∂standardG

theorem signMSE_nonneg (t : ℝ) (δ : (ι → ℝ) → ℝ) (z : ℝ) :
    0 ≤ signMSE t δ z := integral_nonneg fun _ => sq_nonneg _

def seededMSE (seed : QuerySeed) (d : LinearPlan ι κ seed.space) (t : ℝ)
    (r : ℝ × seed.space) := signMSE t (fun y => planOutput d (r.2,y)) r.1

theorem seededMSE_meas (seed : QuerySeed) (d : LinearPlan ι κ seed.space)
    {t : ℝ} (ht : |t| ≤ 1) : StronglyMeasurable (seededMSE seed d t) := by
  let _ := signSample_prob ι ht
  let F : (ℝ × seed.space) × (ι → ℝ) → ℝ := fun r =>
    (planOutput d (r.1.2,commonShift r.1.1 r.2) - priorLocation (t*capBiasUnit) r.1.1)^2
  have hF : Measurable F := by
    have hc : Measurable (fun r : (ℝ × seed.space) × (ι → ℝ) => commonShift r.1.1 r.2) := by
      apply Measurable.of_eval
      intro i
      unfold commonShift
      fun_prop
    exact (((planOutput_meas d).comp ((measurable_snd.comp measurable_fst).prodMk hc)).sub
      (by unfold priorLocation; fun_prop)).pow_const _
  exact hF.stronglyMeasurable.integral_prod_right' (ν := signSample ι t)

theorem shiftedLoss_sign (seed : QuerySeed) (d : LinearPlan ι κ seed.space)
    {t : ℝ} (ht : |t| ≤ 1) (z : ℝ) :
    shiftedLoss seed d (t*capBiasUnit) (signReport t) z =
      ∫ s, seededMSE seed d t (z,s) ∂seed.law := by
  let _ := signSample_prob ι ht
  let a := priorLocation (t*capBiasUnit) z
  have hm : Measurable (fun r => (planOutput d r - a)^2) :=
    ((planOutput_meas d).sub measurable_const).pow_const _
  have hmap : Measurable (Prod.map (id : seed.space → seed.space) (commonShift (ι := ι) z)) :=
    measurable_id.prodMap (commonShift_meas z)
  let F := fun r : seed.space × (ι → ℝ) =>
    (planOutput d (Prod.map id (commonShift z) r) - a)^2
  have hi : Integrable F (seed.law.prod (signSample ι t)) := by
    apply Integrable.of_bound (hm.comp hmap).aestronglyMeasurable ((1+|a|)^2)
    apply ae_of_all
    intro r
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hx : |planOutput d (Prod.map id (commonShift z) r)| ≤ 1 :=
      abs_le.mpr (clipLocation_mem _)
    exact sq_le_sq.mpr ((abs_sub _ _).trans ((add_le_add_left hx _).trans (le_abs_self _)))
  unfold shiftedLoss
  rw [← planLaw_translate seed ht z]
  exact (integral_map hmap.aemeasurable hm.aestronglyMeasurable).trans (integral_prod F hi)

end
end V8.RealModel
