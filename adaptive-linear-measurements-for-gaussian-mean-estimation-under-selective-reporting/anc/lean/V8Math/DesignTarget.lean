import V8Math.DesignAverage

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {m : ℕ} {q : ScorePath} {h ε δ w D c : ℝ}

theorem ScorePath.Budget.target (hb : q.Budget w D) (hq : q.Regular)
    (hh : h ∈ Ioc (0:ℝ) 1) (hp : InBand h ε (q.law 1)) (hm : InBand (-h) ε (q.law (-1)))
    (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space) (hd : AllowedPlan noConstraint false d)
    (ht : sSup (planLosses seed d ε) ≤ δ^2) (hD : 0 < D) :
    (1-(δ/h)^2)/D ≤ averagePrice seed d w := by
  have hh' := hh.1
  have h' := (hb.randomized hq hh hp hm seed d hd).trans ht
  rw [div_le_iff₀ hD,div_pow,sub_le_comm,le_div_iff₀ (sq_pos_of_pos hh')]
  linarith only [h']

theorem ScorePath.Budget.spread (hb : q.Budget w D) (hq : q.Regular)
    (hh : h ∈ Ioc (0:ℝ) 1) (hp : InBand h ε (q.law 1)) (hm : InBand (-h) ε (q.law (-1)))
    (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space) (hd : AllowedPlan noConstraint false d)
    (ht : sSup (planLosses seed d ε) ≤ δ^2) (hD : 0 < D) (hc : 0 ≤ c) (hw : c ≤ w⁻¹-1) :
    (1-(δ/h)^2)/D ≤ meanSpread seed d c :=
  (hb.target hq hh hp hm seed d hd ht hD).trans
    (spread_compare_mean seed d hb.weight hc hw)

theorem spread_away {c η : ℝ} (hc : 0 ≤ c) (_he : 0 < η) (A : Fin m → I → ℝ)
    (ha : ∀ i, designLeverage A i ≤ 1-η) :
    spreadTotal A c * (1+c*η) ≤ m := by
  rw [spreadTotal,Finset.sum_mul]
  apply le_trans _ (design_trace A)
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hl,hu⟩ := design_leverage_range A i
  rw [spreadEntry,div_mul_eq_mul_div,div_le_iff₀
    (by linarith [mul_nonneg hc (sub_nonneg.mpr hu)])]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith [ha i]) hc)) hl

theorem spread_away_mean {c η : ℝ} (hc : 0 ≤ c) (he : 0 < η)
    (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space)
    (ha : ∀ᵐ s ∂seed.law, ∀ i, designLeverage (d.first s) i ≤ 1-η) :
    meanSpread seed d c * (1+c*η) ≤ m := by
  have hl := (spread_integrable seed d hc).mul_const (1+c*η)
  have hh := integral_mono_ae hl (integrable_const (m:ℝ))
    (ha.mono fun s hs => spread_away hc he (d.first s) hs)
  rw [integral_mul_const,integral_const,probReal_univ,one_smul] at hh
  exact hh

end
end V8.RealModel
