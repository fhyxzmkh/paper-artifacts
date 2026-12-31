import V8Math.DesignLoss

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {m : ℕ} (seed : QuerySeed)
  (d : LinearPlan I (Fin m) seed.space) {u η κ w c : ℝ}

def meanSpread (c : ℝ) := ∫ s, spreadTotal (d.first s) c ∂seed.law
def meanOutside (u η : ℝ) := ∫ s, spreadOutside (d.first s) u η ∂seed.law

theorem mean_leverage_int {f : ℝ → ℝ} (mf : Measurable f)
    (hf : ∀ p ∈ Icc (0:ℝ) 1, f p ∈ Icc (0:ℝ) p) :
    Integrable (fun s => ∑ i, f (designLeverage (d.first s) i)) seed.law := by
  have hm (i : I) : Measurable (fun s => f (designLeverage (d.first s) i)) :=
    mf.comp ((design_leverage_meas _ i).comp (plan_first_meas seed d))
  apply integrable_finsetSum
  intro i _
  refine Integrable.of_bound (hm i).aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
  have hp := design_leverage_range (d.first s) i
  rw [Real.norm_eq_abs,abs_of_nonneg (hf _ hp).1]
  exact (hf _ hp).2.trans hp.2

theorem spread_integrable (hc : 0 ≤ c) :
    Integrable (fun s => spreadTotal (d.first s) c) seed.law :=
  mean_leverage_int seed d (f := spreadEntry c) (by unfold spreadEntry;fun_prop)
    (fun _ hp => spread_interval hp hc)

theorem outside_integrable (u η : ℝ) :
    Integrable (fun s => spreadOutside (d.first s) u η) seed.law := by
  have hm : Measurable (spreadCut u η) := Measurable.ite
    (measurableSet_le measurable_const (measurable_const.sub measurable_id')) measurable_id' measurable_const
  exact mean_leverage_int seed d hm (fun _ hp => spread_cut_range hp u η)

theorem spread_compare_mean (hw : w ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ c) (hh : c ≤ w⁻¹-1) :
    averagePrice seed d w ≤ meanSpread seed d c := by
  apply integral_mono (plan_price_int seed d hw) (spread_integrable seed d hc)
  exact fun s => Finset.sum_le_sum fun i _ =>
    spread_compare hw.1 (design_leverage_range (d.first s) i) hc hh

theorem mean_outside_nonneg (u η : ℝ) : 0 ≤ meanOutside seed d u η :=
  integral_nonneg fun s => Finset.sum_nonneg fun i _ =>
    (spread_cut_range (design_leverage_range (d.first s) i) u η).1

theorem spread_average (hκ : 0 < κ) (hu : 0 < u) (he : 0 < η) :
    meanSpread seed d (κ*u^2)+spreadCharge (κ*η)*meanOutside seed d u η ≤ m := by
  have hf := spread_integrable seed d (show 0 ≤ κ*u^2 by positivity)
  have hg := (outside_integrable seed d u η).const_mul (spreadCharge (κ*η))
  have hl : Integrable (fun s => spreadTotal (d.first s) (κ*u^2)+
      spreadCharge (κ*η)*spreadOutside (d.first s) u η) seed.law := hf.add hg
  have h := integral_mono hl (integrable_const (m:ℝ)) (fun s =>
    spread_total (d.first s) hκ hu he)
  rw [integral_add hf hg,integral_const_mul,integral_const,probReal_univ,one_smul] at h
  exact h

end
end V8.RealModel
