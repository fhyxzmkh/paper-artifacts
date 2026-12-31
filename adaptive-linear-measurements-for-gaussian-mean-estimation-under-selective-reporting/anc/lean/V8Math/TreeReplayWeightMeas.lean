import V8Math.TreeReplayAcceptance
import V8Math.TreeReplayIndep
import V8Math.TreeReplayOverflow

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem idealWeight_meas : Measurable c.idealWeight := by
  apply Measurable.of_eval
  intro i
  unfold idealWeight
  split
  · exact c.fullWeight_meas _
  · exact measurable_const

theorem fixedPilot_idealWeight_meas (pilot : Reports c.pilotCount) :
    Measurable (fun w : c.seedPoint × Reports c.searchCount => c.idealWeight (c.appendPilot pilot w)) := by
  exact c.idealWeight_meas.comp (c.appendPilot_meas pilot)

theorem idealWeight_nonneg (w : c.actualInput) (i : Fin c.searchCount) : 0 ≤ c.idealWeight w i := by
  unfold idealWeight
  split
  · rename_i u h
    let E := Search.visitEvent (c.fullPath (c.finalLabel u)) (c.fullProbability w.2)
    by_cases hcoin : w.1 ∈ E
    · unfold fullWeight Search.visitWeight
      rw [Set.indicator_of_mem hcoin]
      exact inv_nonneg.mpr (Search.visit_probability_pos _
        (fun j => (c.fullProbability_range w.2 j).1)).le
    · unfold fullWeight Search.visitWeight
      rw [Set.indicator_of_notMem hcoin]
  · exact zero_le_one

end TreeSearchParameters
end
end V8.RealModel

