import V8Math.TreeWeightedRisk
import V8Math.TreeReplayWeightMeas
import V8Math.TreePilotAverageRisk

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 730000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem fixedPilot_output_risk {μ ε β ρ : ℝ} {P : Measure ℝ}
    (z : Ranks.Zone c.searchCount ε c.t) (hμ : μ ∈ Icc (-1:ℝ) 1) (hp : InBand μ ε P)
    (hD : 16384 ≤ c.divisor) (hB : 0 < c.blocks) (hc : c.selectCount = ranks c.t ε)
    (pilot : Reports c.pilotCount)
    (hgood : |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t))
    (hextra : (∑ j ∈ Finset.range (c.feedback+1), c.extraMeanCost j) ≤ 1/2)
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hBase :
      let X : Reports c.searchCount → ℝ :=
        Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) (ranks c.t ε) (cutoff c.t ε c.searchCount)
      MemLp X 2 (uniformSample c.searchCount) ∧
      |∫ u, X u ∂uniformSample c.searchCount| ≤ radius ε/c.t ∧
      variance X (uniformSample c.searchCount) ≤ 49/((ranks c.t ε:ℝ)*c.t^2))
    (hMoment :
      let D := fun w : c.seedPoint × Reports c.searchCount =>
        Ranks.weightedTailMidpoint (ranks c.t ε) (Search.treeBaseTail c.t)
          (c.idealWeight (c.appendPilot pilot w)) w.2-
        Ranks.weightedTailMidpoint (ranks c.t ε) (Search.treeBaseTail c.t) (fun _ => 1) w.2
      let Q := (uniformSample c.labelCount).prod (copies P c.searchCount)
      MemLp D 2 Q ∧ |∫ w, D w ∂Q| ≤ β/((ranks c.t ε:ℝ)*c.t) ∧
      √(∫ w, D w^2 ∂Q) ≤ ρ/(√(ranks c.t ε:ℝ)*c.t)) :
    (∫ w : c.seedPoint × Reports c.searchCount, (c.strategy.output (c.appendPilot pilot w)-μ)^2
        ∂(uniformSample c.labelCount).prod (copies P c.searchCount)) ≤
      (∫ u, (Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) (ranks c.t ε)
        (cutoff c.t ε c.searchCount) u)^2 ∂uniformSample c.searchCount) +
      (4*β+28*ρ+2*ρ^2)*(radius ε^2/c.t^4) +
      4*((4*(c.blockSize:ℝ)^2)/(9*c.blocks)) + 8*exp (-(ranks c.t ε:ℝ)/10) +
      8*exp (-(ranks c.t ε:ℝ)/4) := by
  let _ := hp.1
  let M := uniformSample c.labelCount
  let Q := M.prod (copies P c.searchCount)
  let A := {w : c.seedPoint × Reports c.searchCount |
    (c.actualState (c.feedback+1) (c.appendPilot pilot w)).stopped = true}
  let Y := fun w => c.strategy.output (c.appendPilot pilot w)
  let wgt := fun w => c.idealWeight (c.appendPilot pilot w)
  have mY : Measurable Y := c.strategy.output_meas.comp (c.appendPilot_meas pilot)
  have mA : MeasurableSet A := (c.appendPilot_meas pilot) c.abortEvent_meas
  have hIn (w : c.seedPoint × Reports c.searchCount) : Y w ∈ Icc (-1:ℝ) 1 := clipLocation_mem _
  have ht : 1 ≤ c.t := by linarith [z.big]
  have hseed : ∀ᵐ w ∂Q, ∀ i, w.1 i < 1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=M) (ν:=copies P c.searchCount)).ae c.almostEveryCoin_lt_one
  have hY : ∀ᵐ w ∂Q, w ∉ A →
      Y w = clipLocation (Ranks.weightedTailMidpoint (ranks c.t ε)
        (Search.treeBaseTail c.t) (wgt w) w.2) := by
    filter_upwards [hseed] with w hcoin hn
    have hclose : (c.actualState (c.feedback+1) (c.appendPilot pilot w)).stopped = false := by
      simpa only [A,mem_ofPred_eq,Bool.not_eq_true] using hn
    have hsearch : ((c.appendPilot pilot w).2 ∘ c.searchEmbedding) = w.2 := by
      funext i
      change Fin.addCases (motive:=fun _ => ℝ) w.2 pilot (Fin.castAdd c.pilotCount i) = w.2 i
      rw [Fin.addCases_left]
    have hEq := c.strategy_output_ideal ht hD (c.appendPilot pilot w) hcoin hclose
    rw [hc,hsearch] at hEq
    exact hEq
  have hRisk := Search.weighted_search_conditional_risk M z hμ hp
    (w:=wgt) mY hIn mA hY hβ hρ hBase hMoment
  have hAbort := c.goodPilot_abort_probability hp ⟨z.sel.1.le,z.sel.2⟩ ht hD hB pilot hgood hextra
  exact hRisk.trans (by linarith only [hAbort])

end TreeSearchParameters
end
end V8.RealModel
