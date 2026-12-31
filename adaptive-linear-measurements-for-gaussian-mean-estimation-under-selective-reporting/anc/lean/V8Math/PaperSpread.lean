import V8Math.SpreadOutside

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open Asymptotics
open scoped Topology

/-- sharp.tex, necessary concentration. The threshold in the first assertion is
    independent of dimension, width, seed distribution, and the row budget.
    In the second assertion the sample size and design may vary with the index. -/
theorem paper_spread :
    (∃ κ : ℝ, 0 < κ ∧ ∀ ξ : ℝ, 0 < ξ →
      ∃ U : ℝ, ∀ u ≥ U, ∀ ε ∈ Ioc (0:ℝ) (1/2), ∀ N m : ℕ,
      ∀ (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space),
      AllowedPlan noConstraint false d → sSup (planLosses seed d ε) ≤ (radius ε/u)^2 →
      (1-ξ)*starBudget ε u ≤ meanSpread seed d (κ*u^2)) ∧
    (∀ {ι : Type*} {F : Filter ι} {N m : ι → ℕ} {ε u : ι → ℝ}
      (seed : ι → QuerySeed) (d : ∀ i, LinearPlan (Fin (N i)) (Fin (m i)) (seed i).space),
      (∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2)) → Tendsto u F atTop →
      (∀ᶠ i in F, AllowedPlan noConstraint false (d i)) →
      (∀ᶠ i in F, sSup (planLosses (seed i) (d i) (ε i)) ≤ (radius (ε i)/u i)^2) →
      IsEquivalent F (fun i => (m i : ℝ)) (fun i => starBudget (ε i) (u i)) →
      ∀ η : ℝ, 0 < η →
        IsLittleO F (fun i => meanOutside (seed i) (d i) (u i) η) (fun i => (m i : ℝ))) :=
  ⟨⟨spreadConstant,spreadConstant_pos,fun _ hx => spread_uniform hx⟩,
    fun seed d => spread_outside_limit seed d⟩

end
end V8.RealModel
