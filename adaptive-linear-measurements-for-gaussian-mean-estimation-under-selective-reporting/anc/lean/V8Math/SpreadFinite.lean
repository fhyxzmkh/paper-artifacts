import V8Math.SpreadRatio

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open TailBridge

variable {ε u δ : ℝ} {I : Type} [Fintype I] {m : ℕ}
    (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space)

theorem spread_deficit (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 129 ≤ u)
    (hδ : δ = radius ε/u) :
    spreadFactor u*starBudget ε u ≤
      (1-(δ/(radius ε/spreadSite u))^2)/ceiling ε (spreadSite u) := by
  have hr := (radius_bounds he.1 he.2).1
  have ht := (spread_site_large hu).1
  have htp : 0 < spreadSite u := by linarith
  have hp : 0 < u := by linarith
  have hc : 0 < ceiling ε (spreadSite u) := by
    have := phi_pos (spreadSite u)
    have := base_positive he
    unfold ceiling leading
    positivity
  rw [hδ,show radius ε/u/(radius ε/spreadSite u) = spreadSite u/u by field_simp,
    le_div_iff₀ hc]
  exact star_deficit he hu

theorem spread_finite (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 129 ≤ u)
    (hd : AllowedPlan noConstraint false d)
    (hδ : sSup (planLosses seed d ε) ≤ (radius ε/u)^2) :
    spreadFactor u*starBudget ε u ≤ meanSpread seed d (spreadConstant*u^2) := by
  obtain ⟨b,w,hb,hh⟩ := fixed_bridge he (spread_site_large hu).1
  have h := spread_price_scale hu
  rw [← hb] at h
  have hp := mul_nonneg spreadConstant_pos.le (sq_nonneg u)
  have hn := w.safe.spread w.shift w.h_one w.cal w.w_range w.info_cost w.mixed_cost
    w.ceiling_pos hp h seed d hd hδ
  rw [hh,hb] at hn
  exact (spread_deficit he hu rfl).trans hn

theorem spread_loss (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 129 ≤ u)
    (hd : AllowedPlan noConstraint false d)
    (hδ : sSup (planLosses seed d ε) ≤ (radius ε/u)^2) {η : ℝ} (hη : 0 < η) :
    spreadFactor u*starBudget ε u +
      spreadCharge (spreadConstant*η)*meanOutside seed d u η ≤ m :=
  (add_le_add (spread_finite seed d he hu hd hδ) le_rfl).trans
    (spread_average seed d spreadConstant_pos (by linarith) hη)

theorem spread_uniform_gap (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 129 ≤ u)
    (hd : AllowedPlan noConstraint false d)
    (hδ : sSup (planLosses seed d ε) ≤ (radius ε/u)^2) {η : ℝ} (hη : 0 < η)
    (ha : ∀ᵐ s ∂seed.law, ∀ i, designLeverage (d.first s) i ≤ 1-η) :
    spreadFactor u*starBudget ε u*(1+spreadConstant*u^2*η) ≤ m := by
  have hp := spreadConstant_pos
  exact (mul_le_mul_of_nonneg_right (spread_finite seed d he hu hd hδ)
    (by positivity : 0 ≤ 1+spreadConstant*u^2*η)).trans
    (spread_away_mean (by positivity) hη seed d ha)

end
end V8.RealModel
