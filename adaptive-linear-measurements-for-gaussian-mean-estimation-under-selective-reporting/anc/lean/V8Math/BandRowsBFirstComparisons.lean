import V8Math.BandRowA100000
import V8Math.ScreenB599700Certificate
import V8Math.ScreenB592400Certificate

set_option autoImplicit false
set_option maxRecDepth 16000

namespace V8.RealModel
noncomputable section

open ScreenGrid

private def bandRowB599700 : BandTableRow :=
  ⟨491,28,220,200,21055,66,599700,13890,17373,17401,none⟩

private def bandRowB592400 : BandTableRow :=
  ⟨485,28,220,200,21055,66,592400,13899,17395,17422,none⟩

theorem band_row_B599700 {N : ℕ} (hN : 10^6 ≤ N) :
    batchMinimax N 599700 2 (1/2) < (17373:ℝ)/1000000 ∧
    (17401:ℝ)/1000000 < fixedMinimax N 856715 (1/2) := by
  have hr : bandRowB599700 ∈ bandPanelB := by decide +kernel
  have hmem : bandRowB599700 ∈ bandPanelA ++ bandPanelB := List.mem_append.mpr (Or.inr hr)
  exact ⟨bandRowB599700.risk_strict_of_checked_design hN hmem screenB599700Design
    screenB599700RiskBound_lt, QuadCheck.fixedBandPanelB_lower hr (show 856715 ≤ N by omega)⟩

theorem band_row_B592400 {N : ℕ} (hN : 10^6 ≤ N) :
    batchMinimax N 592400 2 (1/2) < (17395:ℝ)/1000000 ∧
    (17422:ℝ)/1000000 < fixedMinimax N 846286 (1/2) := by
  have hr : bandRowB592400 ∈ bandPanelB := by decide +kernel
  have hmem : bandRowB592400 ∈ bandPanelA ++ bandPanelB := List.mem_append.mpr (Or.inr hr)
  exact ⟨bandRowB592400.risk_strict_of_checked_design hN hmem screenB592400Design
    screenB592400RiskBound_lt, QuadCheck.fixedBandPanelB_lower hr (show 846286 ≤ N by omega)⟩

end
end V8.RealModel

