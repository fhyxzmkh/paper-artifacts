import V8Math.BandRowA100000
import V8Math.ScreenB531900Certificate

set_option autoImplicit false
set_option maxRecDepth 16000

namespace V8.RealModel
noncomputable section

open ScreenGrid

def bandRowB531900 : BandTableRow :=
  ⟨435,28,220,200,21055,66,531900,13981,17594,17611,none⟩

theorem band_row_B531900 {N : ℕ} (hN : 10^6 ≤ N) :
    batchMinimax N 531900 2 (1/2) < (17594:ℝ)/1000000 ∧
    (17611:ℝ)/1000000 < fixedMinimax N 759858 (1/2) := by
  have hr : bandRowB531900 ∈ bandPanelB := by decide +kernel
  have hmem : bandRowB531900 ∈ bandPanelA ++ bandPanelB := List.mem_append.mpr (Or.inr hr)
  exact ⟨bandRowB531900.risk_strict_of_checked_design hN hmem screenB531900Design
    screenB531900RiskBound_lt, QuadCheck.fixedBandPanelB_lower hr (show 759858 ≤ N by omega)⟩

end
end V8.RealModel
