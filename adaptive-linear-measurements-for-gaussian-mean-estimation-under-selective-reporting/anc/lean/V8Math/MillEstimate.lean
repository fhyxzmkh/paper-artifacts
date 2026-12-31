import V8Math.MillTrial

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k : ℕ} {h : ℝ → ℝ}

theorem mill_trial_reduce (hp : MillPilot n) (hk : k ≤ 100)
    (hh : BandShape h) (hr : 0 ≤ shapeBias h)
    (hm : ∀ z : ℝ, |z| ≤ 2.25 →
      (z+millBudget k*millA h z)^2+millBudget k*millB2 h z ≤
        millMajor (millBudget k) (1-shapeBias h) z) :
    (∫ x, millTrial n k x ∂gainInputLaw n k 0 0.012 h) ≤
      millEnd (pilotScale n 0.012) (millBudget k) := by
  let _ := hh.prob mill_band
  have hi := (millTrial_bound n k).integrable (millTrial_meas n k) (μ := gainInputLaw n k 0 0.012 h)
  have hi' := hi.integral_prod_left
  rw [integral_prod _ hi]
  simp only [millTrial] at hi' ⊢
  exact mill_pilot_reduce hp hk hh hr hi'
    (fun y hy => (millLoss_le hh k (pilotZ n 0.012 y)).trans (hm (pilotZ n 0.012 y) hy))
    (fun y => millLoss_clip hh k (pilotZ n 0.012 y))

theorem mill_trial_uniform (hp : MillPilot n) (hk : k ≤ 100)
    (hm : ∀ h : ℝ → ℝ, BandShape h → 0 ≤ shapeBias h → ∀ z : ℝ, |z| ≤ 2.25 →
      (z+millBudget k*millA h z)^2+millBudget k*millB2 h z ≤
        millMajor (millBudget k) (1-shapeBias h) z)
    (hh : BandShape h) :
    (∫ x, millTrial n k x ∂gainInputLaw n k 0 0.012 h) ≤
      millEnd (pilotScale n 0.012) (millBudget k) := by
  rcases le_total 0 (shapeBias h) with hr|hr
  · exact mill_trial_reduce hp hk hh hr (hm _ hh hr)
  have hn : 0 ≤ shapeBias (reflectShape h) := by rw [shapeBias_reflect];exact neg_nonneg.mpr hr
  rw [millTrial_symmetry hh]
  exact mill_trial_reduce hp hk hh.reflect hn (hm _ hh.reflect hn)

theorem mill_plan_clipping {μ : ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1) (hp : MillPilot n)
    (seed : QuerySeed) (z : seed.space × (GainSite n k 0 → ℝ)) :
    (planOutput (millRule.plan n k 0 0.012 seed.space) z-μ)^2 ≤
      millUnit^2*millTrial n k (gainInputs μ z.2) := by
  have h₀ := millUnit_pos
  have he := planLoss_bound (millRule.plan n k 0 0.012 seed.space) hμ z
  rw [millTrial,millLoss,← millOutcome_error,mul_min_of_nonneg _ _ (sq_nonneg millUnit),
    mul_div_cancel₀ _ (sq_pos_of_pos h₀).ne']
  refine le_min ?_ he
  rcases z with ⟨s,y⟩
  rw [millRule.output hp.npos (by norm_num) μ]
  exact (clipLocation_sq hμ _).trans_eq (by rw [add_sub_cancel_left,mul_pow];rfl)

end
end V8.RealModel
