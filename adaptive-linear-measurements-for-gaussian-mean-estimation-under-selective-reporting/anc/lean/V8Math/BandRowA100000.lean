import V8Math.ScreenA100000Certificate
import V8Math.ScreenStrategyRows
import V8Math.ProjectedFixedBand

set_option autoImplicit false
set_option maxRecDepth 16000

namespace V8.RealModel
noncomputable section

open ScreenGrid

theorem BandTableRow.risk_strict_of_checked_design {N : ℕ} (hN : 10^6 ≤ N) (r : BandTableRow)
    (hr : r ∈ bandPanelA ++ bandPanelB)
    (d : CheckedDesign (r.pairThousands*1000) r.retained r.correctionSize r.immediateCap r.thresholdMicros)
    (h : d.riskBound < (r.upperMillionths:ℝ)/10^6) :
    batchMinimax N r.queries 2 (1/2) < (r.upperMillionths:ℝ)/1000000 := by
  have h' := (r.risk_le_of_checked_design hr hN d).trans_lt h
  simpa only [show (10:ℝ)^6 = 1000000 by norm_num] using h'

def bandRowA100000 : BandTableRow :=
  ⟨74,23,180,100,31874,139,100000,15576,21378,21441,some 22021⟩

theorem band_row_A100000 {N : ℕ} (hN : 10^6 ≤ N) :
    batchMinimax N 100000 2 (1/2) < (21378:ℝ)/1000000 ∧
    (21441:ℝ)/1000000 < fixedMinimax N 125000 (1/2) ∧
    (22021:ℝ)/1000000 < fixedMinimax N 100000 (1/2) := by
  have hr : bandRowA100000 ∈ bandPanelA := by decide +kernel
  have hmem : bandRowA100000 ∈ bandPanelA ++ bandPanelB := List.mem_append.mpr (Or.inl hr)
  exact ⟨bandRowA100000.risk_strict_of_checked_design hN hmem screenA100000Design screenA100000RiskBound_lt,
    QuadCheck.fixedBandPanelA_lower hr (show 125000 ≤ N by omega),
    QuadCheck.fixedBandPanelA_equal_lower hr (show 100000 ≤ N by omega)⟩

end
end V8.RealModel
