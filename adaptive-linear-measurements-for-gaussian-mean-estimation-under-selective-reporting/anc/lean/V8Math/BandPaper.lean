import V8Math.BandPanelNumerics
import V8Math.ProjectedFixedBand
import V8Math.BandFigure

set_option autoImplicit false
namespace V8.RealModel
noncomputable section

private theorem band_panel_A_equal_fits {r : BandTableRow} (hr : r ∈ bandPanelA) :
    r.queries ≤ 1000000 := by
  have hh : bandPanelA.all (fun r => decide (r.queries ≤ 1000000)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh r hr)

theorem band_panel_A_expanded_lower {N : ℕ} (hN : 10^6 ≤ N) :
    bandExpandedLowerRows N 5 4 bandPanelA :=
  band_expanded_lower_of_certificates
    (fun r hr => (band_panel_A_rows r hr).2.2.2.2.2.trans hN)
    (fun _ hr => (QuadCheck.fixedBandPanelAChecks hr).1)

theorem band_panel_A_equal_lower {N : ℕ} (hN : 10^6 ≤ N) :
    bandEqualLowerRows N bandPanelA :=
  band_equal_lower_of_certificates (fun _ hr => (band_panel_A_equal_fits hr).trans hN)
    (fun _ hr => (QuadCheck.fixedBandPanelAChecks hr).2)

theorem band_panel_B_expanded_lower {N : ℕ} (hN : 10^6 ≤ N) :
    bandExpandedLowerRows N 10 7 bandPanelB :=
  band_expanded_lower_of_certificates
    (fun r hr => (band_panel_B_rows r hr).2.2.2.2.2.trans hN)
    (fun _ hr => QuadCheck.fixedBandPanelBChecks hr)

theorem band_target_ranges {N : ℕ} (hN : 10^6 ≤ N) :
    (∀ δ : ℝ, δ^2 ∈ Set.Icc (0.01736:ℝ) 0.02144 →
      ∃ m₁ m₂ : ℕ, targetQueryBudget N 1 (1/2) δ = (m₁:WithTop ℕ) ∧
        targetQueryBudget N 2 (1/2) δ = (m₂:WithTop ℕ) ∧ (m₂:ℝ) < 0.8*(m₁:ℝ)) ∧
    (∀ δ : ℝ, δ^2 ∈ Set.Icc (0.01736:ℝ) 0.01760 →
      ∃ m₁ m₂ : ℕ, targetQueryBudget N 1 (1/2) δ = (m₁:WithTop ℕ) ∧
        targetQueryBudget N 2 (1/2) δ = (m₂:WithTop ℕ) ∧ (m₂:ℝ) < 0.7*(m₁:ℝ)) :=
  band_targets_from_rows hN (band_panel_A_upper hN) (band_panel_A_expanded_lower hN)
    (band_panel_B_upper hN) (band_panel_B_expanded_lower hN)

theorem band_integer_ranges {N : ℕ} (hN : 10^6 ≤ N) :
    (∀ m : ℕ, 100000 ≤ m → m ≤ 600000 →
      batchMinimax N m 2 (1/2) <
        min (0.976*batchMinimax N m 1 (1/2)) (batchMinimax N ⌈(5:ℝ)/4*m⌉₊ 1 (1/2))) ∧
    (∀ m : ℕ, 532000 ≤ m → m ≤ 600000 →
      batchMinimax N m 2 (1/2) < batchMinimax N ⌈(10:ℝ)/7*m⌉₊ 1 (1/2)) :=
  band_budgets_from_rows (band_panel_A_upper hN) (band_panel_A_expanded_lower hN)
    (band_panel_A_equal_lower hN) (band_panel_B_upper hN) (band_panel_B_expanded_lower hN)

theorem bandFigure_risk {N : ℕ} (hN : 10^6 ≤ N) {step : BandFigureStep} (hs : step ∈ bandFigureSteps)
    {m : ℕ} (hm : step.firstBudget ≤ m) (hM : m ≤ step.lastBudget) :
    batchMinimax N m 2 (1/2) < (step.adaptiveUpperMillionths:ℝ)/1000000 ∧
      (step.fixedLowerMillionths:ℝ)/1000000 < batchMinimax N m 1 (1/2) :=
  bandFigure_risk_of_rows (band_panel_A_upper hN) (band_panel_A_equal_lower hN) hs hm hM

end
end V8.RealModel