import V8Math.BandRowA100000
import V8Math.ScreenA537900Certificate
import V8Math.ScreenB585100Certificate

set_option autoImplicit false
set_option maxRecDepth 16000

namespace V8.RealModel
noncomputable section

open ScreenGrid

private def bandRowA537900 : BandTableRow :=
  ⟨440,28,220,200,21055,66,537900,14076,17572,17829,some 18242⟩

private def bandRowB585100 : BandTableRow :=
  ⟨479,28,220,200,21055,66,585100,13908,17418,17443,none⟩

theorem band_row_A537900 {N : ℕ} (hN : 10^6 ≤ N) :
    batchMinimax N 537900 2 (1/2) < (17572:ℝ)/1000000 ∧
    (17829:ℝ)/1000000 < fixedMinimax N 672375 (1/2) ∧
    (18242:ℝ)/1000000 < fixedMinimax N 537900 (1/2) := by
  have hr : bandRowA537900 ∈ bandPanelA := by decide +kernel
  have hmem : bandRowA537900 ∈ bandPanelA ++ bandPanelB := List.mem_append.mpr (Or.inl hr)
  exact ⟨bandRowA537900.risk_strict_of_checked_design hN hmem screenA537900Design
      screenA537900RiskBound_lt, QuadCheck.fixedBandPanelA_lower hr (show 672375 ≤ N by omega),
    QuadCheck.fixedBandPanelA_equal_lower hr (show 537900 ≤ N by omega)⟩

theorem band_row_B585100 {N : ℕ} (hN : 10^6 ≤ N) :
    batchMinimax N 585100 2 (1/2) < (17418:ℝ)/1000000 ∧
    (17443:ℝ)/1000000 < fixedMinimax N 835858 (1/2) := by
  have hr : bandRowB585100 ∈ bandPanelB := by decide +kernel
  have hmem : bandRowB585100 ∈ bandPanelA ++ bandPanelB := List.mem_append.mpr (Or.inr hr)
  exact ⟨bandRowB585100.risk_strict_of_checked_design hN hmem screenB585100Design
    screenB585100RiskBound_lt, QuadCheck.fixedBandPanelB_lower hr (show 835858 ≤ N by omega)⟩

end
end V8.RealModel
