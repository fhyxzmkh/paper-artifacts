import V8Math.HeatApprox

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

theorem integral_le_via_fatou {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {u : ℕ → X → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (mf : Measurable f) (hf : ∀ x, 0 ≤ f x) (hu : ∀ n, Integrable (u n) μ)
    (h0 : ∀ n x, 0 ≤ u n x) (hc : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hle : ∀ n, (∫ x, u n x ∂μ) ≤ b n) (hb : Tendsto b atTop (𝓝 B)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hb0 : 0 ≤ B := ge_of_tendsto' hb fun n => (integral_nonneg (h0 n)).trans (hle n)
  have hh := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun n x => ENNReal.ofReal (u n x))
    (fun n => (hu n).aemeasurable.ennreal_ofReal)
  have he (x : X) : liminf (fun n => ENNReal.ofReal (u n x)) atTop = ENNReal.ofReal (f x) :=
    (ENNReal.tendsto_ofReal (hc x)).liminf_eq
  simp_rw [he] at hh
  have h1 (n : ℕ) : (∫⁻ x, ENNReal.ofReal (u n x) ∂μ) ≤ ENNReal.ofReal (b n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hu n) (ae_of_all _ (h0 n))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have h := hh.trans ((liminf_le_liminf (Eventually.of_forall h1)).trans_eq
    (ENNReal.tendsto_ofReal hb).liminf_eq)
  have ha : 0 ≤ᵐ[μ] f := ae_of_all _ hf
  have hi : Integrable f μ := ⟨mf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal ha).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi ha] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hb0).mp h⟩

theorem heat_approx_mean {f : ℝ → ℝ} {u : ℕ → HeatDatum} {a : ℝ}
    (hu : ∀ n x, (u n).f x ≤ f x+3)
    (hc : ∀ x, Tendsto (fun n => (u n).f x) atTop (𝓝 (f x)))
    (hi : Integrable (fun y => f (a*y)) standardG) :
    Tendsto (fun n => ∫ y, (u n).f (a*y) ∂standardG)
      atTop (𝓝 (∫ y, f (a*y) ∂standardG)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => f (a*y)+3)
    (fun n => ((u n).fc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (hi.add (integrable_const 3)) ?_ (ae_of_all _ fun _ => hc _)
  intro n
  exact ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg ((u n).mp.le.trans ((u n).lower _))]
    exact hu n _

end
end V8.RealModel
