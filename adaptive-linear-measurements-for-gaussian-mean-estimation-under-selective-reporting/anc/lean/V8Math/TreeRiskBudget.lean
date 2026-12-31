import V8Math.TreePilotLoss
import V8Math.TreeAllowance

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 560000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem risk_from_oracle_bounds {ε ξ β ρ : ℝ} (z : Ranks.Zone c.searchCount ε c.t)
    (hξ : 0 < ξ) (hpcount : c.pilotCount = ⌈(c.searchCount:ℝ)/c.t^2⌉₊)
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hCorr : 4*β+28*ρ+2*ρ^2 ≤ ξ/3)
    (hOver : (4*(c.blockSize:ℝ)^2)/(9*c.blocks) ≤ (2048/3)*radius ε^2/c.t^5)
    (hShort : exp (-(ranks c.t ε:ℝ)/10) ≤ 12000*radius ε^2/c.t^6)
    (hT : 45000000/ξ ≤ c.t)
    (hBase : ∀ {μ : ℝ} {P : Measure ℝ}, InBand μ ε P →
      let X := Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) (ranks c.t ε) (cutoff c.t ε c.searchCount)
      (∫ u, X u^2 ∂uniformSample c.searchCount) + 8*exp (-(ranks c.t ε:ℝ)/4) ≤
        radius ε^2*(1/c.t^2-2/c.t^4+(ξ/3)/c.t^4))
    (hCond : ∀ {μ : ℝ} {P : Measure ℝ}, InBand μ ε P → μ ∈ Icc (-1:ℝ) 1 →
      ∀ pilot : Reports c.pilotCount, |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t) →
      (∫ w : c.seedPoint × Reports c.searchCount, (c.strategy.output (c.appendPilot pilot w)-μ)^2
        ∂(uniformSample c.labelCount).prod (copies P c.searchCount)) ≤
      (∫ u, (Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) (ranks c.t ε)
        (cutoff c.t ε c.searchCount) u)^2 ∂uniformSample c.searchCount) +
      (4*β+28*ρ+2*ρ^2)*(radius ε^2/c.t^4) +
      4*((4*(c.blockSize:ℝ)^2)/(9*c.blocks)) + 8*exp (-(ranks c.t ε:ℝ)/10) +
      8*exp (-(ranks c.t ε:ℝ)/4)) :
    c.strategy.risk ε ≤ radius ε^2*(1/c.t^2-2/c.t^4+ξ/c.t^4) := by
  apply c.strategy.risk_le z.sel.1.le
  intro μ hμ P hp
  let _ := hp.1
  let A := radius ε
  let t := c.t
  let k := ranks t ε
  let R := (∫ u, (Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) k
      (cutoff t ε c.searchCount) u)^2 ∂uniformSample c.searchCount) +
      (4*β+28*ρ+2*ρ^2)*(A^2/t^4) +
      4*((4*(c.blockSize:ℝ)^2)/(9*c.blocks)) + 8*exp (-(k:ℝ)/10) +
      8*exp (-(k:ℝ)/4)
  have hR : 0 ≤ R := by
    dsimp only [R]
    positivity
  have hLoss := c.loss_from_fixedPilot hμ hR (hCond hp hμ)
  let bad := {p : Reports c.pilotCount | 1/(16*t) < |c.pilotAverage p-(∫ x, x ∂P)|}
  have hPilot : (copies P c.pilotCount).real bad ≤ 3538944*A^2/t^7 := by
    have hEq := congrArg (fun m : ℕ => (copies P m).real
        {p : Reports m | 1/(16*t) < |grandAverage p-(∫ x, x ∂P)|}) hpcount
    exact hEq.trans_le (Search.rounded_pilot_remainder z hp)
  have ht := z.tp
  have ht1 : 1 ≤ t := by linarith [z.big]
  have hn : 0 ≤ A^2/t^4 := by positivity
  have hC := mul_le_mul_of_nonneg_right hCorr hn
  have hRem (j : ℕ) (hj : 5 ≤ j) : A^2/t^j ≤ A^2/t^5 :=
    div_le_div_of_nonneg_left (sq_nonneg A) (by positivity) (pow_le_pow_right₀ ht1 hj)
  have hSum : 4*((4*(c.blockSize:ℝ)^2)/(9*c.blocks)) + 8*exp (-(k:ℝ)/10) +
        4*(copies P c.pilotCount).real bad ≤ 15000000*(A^2/t^5) := by
    have hO : (4*(c.blockSize:ℝ)^2)/(9*c.blocks) ≤ (2048/3)*(A^2/t^5) :=
      hOver.trans_eq (by unfold A t; ring)
    have hS := hShort.trans (by
      calc
        _ = 12000*(A^2/t^6) := by unfold A t; ring
        _ ≤ 12000*(A^2/t^5) := mul_le_mul_of_nonneg_left (hRem 6 (by decide)) (by norm_num))
    have hP := hPilot.trans (by
      calc
        _ = 3538944*(A^2/t^7) := by ring
        _ ≤ 3538944*(A^2/t^5) := mul_le_mul_of_nonneg_left (hRem 7 (by decide)) (by norm_num))
    change exp (-(k:ℝ)/10) ≤ 12000*(A^2/t^5) at hS
    linarith only [hO,hS,hP,show 0 ≤ A^2/t^5 by positivity]
  have hRem' : 15000000*(A^2/t^5) ≤ (ξ/3)*(A^2/t^4) := by
    have h := (div_le_iff₀ hξ).mp hT
    calc
      _ = (15000000/t)*(A^2/t^4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mpr (by linarith only [h])) hn
  change c.strategy.loss μ P ≤ radius ε^2*(1/t^2-2/t^4+ξ/t^4)
  apply hLoss.trans
  change R+4*(copies P c.pilotCount).real bad ≤ _
  dsimp only [R]
  have hBase' : (∫ u, (Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) k
      (cutoff t ε c.searchCount) u)^2 ∂uniformSample c.searchCount) +
      8*exp (-(k:ℝ)/4) ≤ A^2*(1/t^2-2/t^4+(ξ/3)/t^4) := hBase hp
  have hMain : A^2*(1/t^2-2/t^4+(ξ/3)/t^4)+2*((ξ/3)*(A^2/t^4)) ≤
      radius ε^2*(1/t^2-2/t^4+ξ/t^4) := by unfold A; ring_nf; exact le_rfl
  exact (by
    linarith only [hBase',hC,hSum.trans hRem'] :
      _ ≤ A^2*(1/t^2-2/t^4+(ξ/3)/t^4)+2*((ξ/3)*(A^2/t^4))).trans hMain

end TreeSearchParameters
end
end V8.RealModel
