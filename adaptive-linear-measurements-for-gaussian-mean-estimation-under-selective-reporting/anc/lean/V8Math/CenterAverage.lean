import V8Math.CenterExperiment

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
  {a τ ε : ℝ}

theorem centerTrial_le (seed : QuerySeed) (d : LinearPlan I K seed.space)
    (hP : InBand a ε P) (τ z : ℝ) :
    (∫ w, centerTrial seed d a τ (w,z) ∂planLaw I seed P) ≤
      sSup (planLosses seed d ε)+centerTail a τ z := by
  by_cases ha : a+τ*z ∈ Icc (-1:ℝ) 1
  · rw [centerTrial_eq]
    exact le_add_of_le_of_nonneg (le_csSup (bddAbove_Icc.mono (planLosses_range seed d ε))
      ⟨_,ha,_,hP.translate (τ*z),rfl⟩) (centerTail_nonneg _ _ _)
  have hh : 1-|a| < |τ*z| := by
    by_contra! hh
    apply ha
    exact abs_le.mp ((abs_add_le _ _).trans (by linarith))
  have hl : 0 ≤ sSup (planLosses seed d ε) :=
    Real.sSup_nonneg (fun _ h => (planLosses_range seed d ε h).1)
  have hx (w) : centerTrial seed d a τ (w,z) ≤ centerEnvelope a τ z :=
    centerEnvelope_bound (clipLocation_mem _) _ _ _
  have hi : Integrable (fun w => centerTrial seed d a τ (w,z)) (planLaw I seed P) := by
    apply Integrable.of_bound ((centerTrial_meas seed d a τ).comp
      (measurable_id'.prodMk measurable_const)).aestronglyMeasurable (centerEnvelope a τ z)
    filter_upwards with w
    change ‖centerTrial seed d a τ (w,z)‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ centerTrial seed d a τ (w,z) from sq_nonneg _)]
    exact hx _
  rw [centerTail,indicator_of_mem (show z ∈ {x : ℝ | 1-|a| < |τ*x|} from hh)]
  refine (integral_mono hi (integrable_const _) hx).trans ?_
  rw [integral_const,probReal_univ,one_smul]
  exact le_add_of_nonneg_left hl

theorem centerTrial_average (seed : QuerySeed) (d : LinearPlan I K seed.space)
    (hP : InBand a ε P) (τ : ℝ) :
    (∫ x, centerTrial seed d a τ x ∂(planLaw I seed P).prod standardG) ≤
      sSup (planLosses seed d ε)+centerTailCost a τ := by
  have hi := centerTrial_int seed d P a τ
  have hj : Integrable (fun z => sSup (planLosses seed d ε)+centerTail a τ z) standardG :=
    (integrable_const _).add (centerTail_int a τ)
  rw [integral_prod_symm _ hi]
  apply (integral_mono hi.integral_prod_right hj (centerTrial_le seed d hP τ)).trans
  rw [integral_add (integrable_const _) (centerTail_int a τ),
    integral_const,probReal_univ,one_smul,centerTailCost]

theorem center_seed_average (seed : QuerySeed) (d : LinearPlan I K seed.space)
    (hP : InBand a ε P) (τ : ℝ) :
    Integrable (fun s => latentRisk P τ a (fun y => planOutput d (s,y))) seed.law ∧
    (∫ s, latentRisk P τ a (fun y => planOutput d (s,y)) ∂seed.law) ≤
      sSup (planLosses seed d ε)+centerTailCost a τ := by
  have ht := (measurePreserving_prodAssoc seed.law (repetitions I P) standardG).symm
  have hi := ht.integrable_comp_of_integrable (centerTrial_int seed d P a τ)
  have h := centerTrial_average seed d hP τ
  have he := preserved_integral ht (centerTrial_meas seed d a τ)
  simp only [Function.comp_def] at hi
  rw [integral_prod _ hi] at he
  exact ⟨hi.integral_prod_left,he.symm.trans_le h⟩

end
end V8.RealModel
