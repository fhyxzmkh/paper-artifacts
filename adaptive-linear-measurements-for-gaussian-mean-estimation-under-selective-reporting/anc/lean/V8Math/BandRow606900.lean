import V8Math.BandRowA100000
import V8Math.ScreenA606900Certificate

set_option autoImplicit false
set_option maxRecDepth 16000

namespace V8.RealModel
noncomputable section

open ScreenGrid

private def bandRowA606900 : BandTableRow :=
  ⟨497,28,220,200,21055,66,606900,13982,17352,17613,some 18016⟩

private def bandRowB606900 : BandTableRow :=
  ⟨497,28,220,200,21055,66,606900,13881,17352,17380,none⟩

/-- Both submitted rows use the same two-batch design and upper certificate. -/
theorem band_row_606900 {N : ℕ} (hN : 10^6 ≤ N) :
    batchMinimax N 606900 2 (1/2) < (17352:ℝ)/1000000 ∧
    (17613:ℝ)/1000000 < fixedMinimax N 758625 (1/2) ∧
    (18016:ℝ)/1000000 < fixedMinimax N 606900 (1/2) ∧
    (17380:ℝ)/1000000 < fixedMinimax N 867000 (1/2) := by
  have hA : bandRowA606900 ∈ bandPanelA := by decide +kernel
  have hB : bandRowB606900 ∈ bandPanelB := by decide +kernel
  have hmem : bandRowA606900 ∈ bandPanelA ++ bandPanelB := List.mem_append.mpr (Or.inl hA)
  exact ⟨bandRowA606900.risk_strict_of_checked_design hN hmem screenA606900Design
      screenA606900RiskBound_lt,
    QuadCheck.fixedBandPanelA_lower hA (show 758625 ≤ N by omega),
    QuadCheck.fixedBandPanelA_equal_lower hA (show 606900 ≤ N by omega),
    QuadCheck.fixedBandPanelB_lower hB (show 867000 ≤ N by omega)⟩

end
end V8.RealModel
