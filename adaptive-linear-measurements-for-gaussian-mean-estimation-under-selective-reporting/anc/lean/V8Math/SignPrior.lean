import V8Math.SignExperiment

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι]

theorem sign_shift_size {t : ℝ} (ht : |t| ≤ 0.01) :
    |t*capBiasUnit| ≤ 0.008 := by
  have hb : capBiasUnit ≤ 0.8 := by nlinarith [biasUnit_bounds.2.1]
  rw [abs_mul,abs_of_pos biasUnit_pos]
  exact (mul_le_mul ht hb biasUnit_pos.le (by norm_num)).trans (by norm_num)

theorem sign_seeded_integral {x t : ℝ} (seed : QuerySeed) (d : LinearPlan ι κ seed.space)
    (ht : |t| ≤ x) (he : x ≤ 0.01) :
    Integrable (fun s => signRisk t (fun y => planOutput d (s,y))) seed.law ∧
    (∫ s, signRisk t (fun y => planOutput d (s,y)) ∂seed.law) ≤
      sSup (planLosses seed d x) + 1/10^18 := by
  have hx := (abs_nonneg t).trans ht
  have he1 : x ≤ 1 := by linarith
  have ht1 := ht.trans he1
  have hm := seededMSE_meas seed d ht1
  have eq : shiftedLoss seed d (t*capBiasUnit) (signReport t) =
      fun z => ∫ s, seededMSE seed d t (z,s) ∂seed.law := funext (shiftedLoss_sign seed d ht1)
  have hm' : AEStronglyMeasurable (shiftedLoss seed d (t*capBiasUnit) (signReport t)) standardG := by
    rw [eq]
    exact hm.integral_prod_right'.aestronglyMeasurable
  have h := shiftedLoss_prior seed d hx (sign_shift_size (ht.trans he)) _
    (signReport_inBand ht he1) hm'
  rw [eq] at h
  have hi : Integrable (seededMSE seed d t) (standardG.prod seed.law) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => ?_,?_⟩
    · let _ := signSample_prob ι ht1
      let a := priorLocation (t*capBiasUnit) z
      apply Integrable.of_bound
        (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((1+|a|)^2)
      apply ae_of_all
      intro s
      change ‖seededMSE seed d t (z,s)‖ ≤ (1+|a|)^2
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ seededMSE seed d t (z,s) from
        signMSE_nonneg _ _ _)]
      let F := fun y : ι → ℝ => (planOutput d (s,commonShift z y) - a)^2
      have mF : Measurable F := (((planOutput_meas d).comp
        (measurable_const.prodMk (commonShift_meas _))).sub measurable_const).pow_const _
      have bF (y) : F y ≤ (1+|a|)^2 := by
        have hb : |planOutput d (s,commonShift z y)| ≤ 1 := abs_le.mpr (clipLocation_mem _)
        exact sq_le_sq.mpr ((abs_sub _ _).trans ((add_le_add_left hb _).trans (le_abs_self _)))
      have iF : Integrable F (signSample ι t) := by
        apply Integrable.of_bound mF.aestronglyMeasurable ((1+|a|)^2)
        exact ae_of_all _ fun y => by
          rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F y from sq_nonneg _)]
          exact bF y
      have hF := integral_mono iF (integrable_const _) bF
      rw [integral_const,probReal_univ,one_smul] at hF
      exact hF
    · have e (z s) : ‖seededMSE seed d t (z,s)‖ = seededMSE seed d t (z,s) :=
        (Real.norm_eq_abs _).trans (abs_of_nonneg (signMSE_nonneg _ _ _))
      simp_rw [e]
      exact h.1
  refine ⟨hi.integral_prod_right,?_⟩
  have hz := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  exact hz.trans_le h.2

end
end V8.RealModel
