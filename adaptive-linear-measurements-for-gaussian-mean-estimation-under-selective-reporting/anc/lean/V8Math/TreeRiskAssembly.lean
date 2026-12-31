import V8Math.TreeFixedPilotRisk
import V8Math.TreeRiskBudget
import V8Math.TreeAllowance

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem risk_from_conditional_moments {ε ξ β ρ : ℝ} (z : Ranks.Zone c.searchCount ε c.t)
    (hξ : 0 < ξ) (hD : 16384 ≤ c.divisor) (hB : 0 < c.blocks)
    (hk : c.selectCount = ranks c.t ε) (hpcount : c.pilotCount = ⌈(c.searchCount:ℝ)/c.t^2⌉₊)
    (hextra : (∑ j ∈ Finset.range (c.feedback+1), c.extraMeanCost j) ≤ 1/2)
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hCorr : 4*β+28*ρ+2*ρ^2 ≤ ξ/3)
    (hOver : (4*(c.blockSize:ℝ)^2)/(9*c.blocks) ≤ (2048/3)*radius ε^2/c.t^5)
    (hShort : exp (-(ranks c.t ε:ℝ)/10) ≤ 12000*radius ε^2/c.t^6)
    (hT : 45000000/ξ ≤ c.t)
    (hBase : ∀ {μ : ℝ} {P : Measure ℝ}, InBand μ ε P →
      let X := Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) (ranks c.t ε) (cutoff c.t ε c.searchCount)
      MemLp X 2 (uniformSample c.searchCount) ∧
      |∫ u, X u ∂uniformSample c.searchCount| ≤ radius ε/c.t ∧
      variance X (uniformSample c.searchCount) ≤ 49/((ranks c.t ε:ℝ)*c.t^2) ∧
      (∫ u, X u^2 ∂uniformSample c.searchCount) + 8*exp (-(ranks c.t ε:ℝ)/4) ≤
        radius ε^2*(1/c.t^2-2/c.t^4+(ξ/3)/c.t^4))
    (hMoment : ∀ {μ : ℝ} {P : Measure ℝ}, InBand μ ε P → μ ∈ Icc (-1:ℝ) 1 →
      ∀ pilot : Reports c.pilotCount, |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t) →
      let D := fun w : c.seedPoint × Reports c.searchCount =>
        Ranks.weightedTailMidpoint (ranks c.t ε) (Search.treeBaseTail c.t)
          (c.idealWeight (c.appendPilot pilot w)) w.2-
        Ranks.weightedTailMidpoint (ranks c.t ε) (Search.treeBaseTail c.t) (fun _ => 1) w.2
      let Q := (uniformSample c.labelCount).prod (copies P c.searchCount)
      MemLp D 2 Q ∧ |∫ w, D w ∂Q| ≤ β/((ranks c.t ε:ℝ)*c.t) ∧
      √(∫ w, D w^2 ∂Q) ≤ ρ/(√(ranks c.t ε:ℝ)*c.t)) :
    c.strategy.risk ε ≤ radius ε^2*(1/c.t^2-2/c.t^4+ξ/c.t^4) := by
  refine c.risk_from_oracle_bounds z hξ hpcount hβ hρ hCorr hOver hShort hT
    (fun hp => (hBase hp).2.2.2) ?_
  intro μ P hp hμ p hg
  have hz := hBase hp
  exact c.fixedPilot_output_risk z hμ hp hD hB hk p hg hextra hβ hρ
    ⟨hz.1,hz.2.1,hz.2.2.1⟩ (hMoment hp hμ p hg)

end TreeSearchParameters
end
end V8.RealModel
