import V8Math.TreePilotAverageRisk

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 520000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem loss_from_fixedPilot {μ : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hμ : μ ∈ Icc (-1:ℝ) 1) {R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ pilot : Reports c.pilotCount,
      |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t) →
      (∫ w : c.seedPoint × Reports c.searchCount, (c.strategy.output (c.appendPilot pilot w)-μ)^2
        ∂(uniformSample c.labelCount).prod (copies P c.searchCount)) ≤ R) :
    c.strategy.loss μ P ≤ R+4*(copies P c.pilotCount).real
      {pilot | 1/(16*c.t) < |c.pilotAverage pilot-(∫ x, x ∂P)|} := by
  let Q := (uniformSample c.labelCount).prod (copies P c.searchCount)
  let ν := copies P c.pilotCount
  let G := {pilot : Reports c.pilotCount | |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t)}
  let J := fun z : (c.seedPoint × Reports c.searchCount) × Reports c.pilotCount =>
    c.appendPilot z.2 z.1
  let F := fun z => (c.strategy.output (J z)-μ)^2
  have mG : MeasurableSet G := by
    have hm : Measurable c.pilotAverage := grandAverage_meas _
    exact measurableSet_le (continuous_abs.measurable.comp (hm.sub_const _)) measurable_const
  have hJ := c.appendPilot_joint_law P
  have mF : Measurable F := ((c.strategy.output_meas.comp hJ.measurable).sub_const μ).pow_const 2
  have hFour (z : (c.seedPoint × Reports c.searchCount) × Reports c.pilotCount) : F z ≤ 4 := by
    have h : c.strategy.output (J z) ∈ Icc (-1:ℝ) 1 := clipLocation_mem _
    have hh : |c.strategy.output (J z)-μ| ≤ 2 := abs_le.mpr
      ⟨by linarith [h.1,hμ.2],by linarith [h.2,hμ.1]⟩
    simpa only [F,sq_abs,show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hF0 (p : (c.seedPoint × Reports c.searchCount) × Reports c.pilotCount) : 0 ≤ F p :=
    sq_nonneg _
  have h := Search.average_projected_loss (Q:=Q) (ν:=ν) mF hF0 hFour mG hR (fun y hy => hp y hy)
  rw [c.strategy.loss_input]
  change (∫ z, (c.strategy.output z-μ)^2 ∂(uniformSample c.labelCount).prod (copies P c.totalReports)) ≤ _
  rw [preserved_integral hJ ((c.strategy.output_meas.sub_const μ).pow_const 2)]
  simpa only [G,compl_ofPred,not_le] using h

end TreeSearchParameters
end
end V8.RealModel
