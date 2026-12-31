import V8Math.WeakSmallLimit
import V8Math.WeakRate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open Asymptotics
open scoped Topology

/-- Weak selection, including both leading equivalents and the threshold
    comparison. The filters allow the width and both budgets to vary. -/
def PaperWeak : Prop :=
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ N m ε, BudgetDomain N m ε →
      c*weakRate N m ε ≤ adaptiveMinimax N m ε ∧ adaptiveMinimax N m ε ≤ fixedMinimax N m ε ∧
      fixedMinimax N m ε ≤ C*weakRate N m ε) ∧
    (∀ N ε, 1 ≤ N → ε ∈ Ioc (0:ℝ) (1/2) →
      c*weakRate N N ε ≤ thresholdMinimax N ε ∧
      thresholdMinimax N ε ≤ countRisk N ε (rateThreshold N ε) ∧
      countRisk N ε (rateThreshold N ε) ≤ C*weakRate N N ε)) ∧
  ∀ {ι : Type} {F : Filter ι} {N m : ι → ℕ} {ε : ι → ℝ},
    (∀ᶠ i in F, BudgetDomain (N i) (m i) (ε i)) →
    let A := fun i => adaptiveMinimax (N i) (m i) (ε i)
    let B := fun i => fixedMinimax (N i) (m i) (ε i)
    let T := fun i => m i*ε i^2
    let W := fun i => 1/(N i:ℝ)+(ε i*√(2/π))^2
    let U := fun i => radius (ε i)^2/(2*log (T i))
    (Tendsto N F atTop → Tendsto T F (𝓝 0) → IsEquivalent F A W ∧ IsEquivalent F B W) ∧
    (Tendsto T F atTop → IsEquivalent F A U ∧ IsEquivalent F B U ∧
      IsEquivalent F (fun i => thresholdMinimax (m i) (ε i)) U ∧
      IsEquivalent F (fun i => countRisk (m i) (ε i) (logScale (T i)-2)) U)

theorem paper_weak : PaperWeak := by
  refine ⟨paper_weak_order,?_⟩
  intro ι F N m ε h
  exact ⟨fun hn ht => weak_small_equiv h hn ht,fun ht => weak_large_equiv h ht⟩

end
end V8.RealModel
