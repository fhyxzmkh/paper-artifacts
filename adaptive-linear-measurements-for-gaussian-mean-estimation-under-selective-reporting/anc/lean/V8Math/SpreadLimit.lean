import V8Math.SpreadFinite

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

theorem spread_site_limit : Tendsto spreadSite atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [eventually_ge_atTop (129:ℝ),eventually_ge_atTop (2*x)] with u hu hx
  linarith [(spread_site_large hu).2]

theorem spread_ratio_limit : Tendsto (fun u => spreadSite u/u) atTop (𝓝 1) := by
  have ht : Tendsto (fun u : ℝ => 1-1/u^2) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop 1)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  unfold spreadSite
  field_simp

theorem spread_limit : Tendsto spreadFactor atTop (𝓝 1) := by
  have ht : Tendsto (fun u => 1+64/(spreadSite u)^2) atTop (𝓝 1) := by
    simpa only [Function.comp_def,add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add
        (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp spread_site_limit).const_div_atTop 64)
  simpa only [spreadFactor,one_pow,div_one] using!
    (spread_ratio_limit.pow 6).div ht one_ne_zero

theorem spread_uniform {ξ : ℝ} (hx : 0 < ξ) :
    ∃ U : ℝ, ∀ u ≥ U, ∀ ε ∈ Ioc (0:ℝ) (1/2), ∀ N m : ℕ,
    ∀ (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space),
    AllowedPlan noConstraint false d → sSup (planLosses seed d ε) ≤ (radius ε/u)^2 →
    (1-ξ)*starBudget ε u ≤ meanSpread seed d (spreadConstant*u^2) := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 ((eventually_ge_atTop (129:ℝ)).and
    (spread_limit.eventually (le_mem_nhds (show 1-ξ < 1 by linarith))))
  refine ⟨U,fun u hu ε he N m seed d hd hδ => ?_⟩
  have ht := (hU u hu).1
  exact (mul_le_mul_of_nonneg_right (hU u hu).2 (star_positive he (by linarith)).le).trans
    (spread_finite seed d he ht hd hδ)

end
end V8.RealModel
