import V8Math.ScreenBlockDesign
import V8Math.ScreenStrategyRows
import V8Math.ScreenA268900Numeric
import V8Math.ScreenA268900Margin
import V8Math.ProjectedFixedRowA268900

set_option autoImplicit false
namespace V8.RealModel
noncomputable section

open ScreenGrid

def bandRowA268900 : BandTableRow :=
  ⟨210,26,200,150,26218,90,268900,14646,18970,19171,some 19644⟩

theorem bandRowA268900_mem : bandRowA268900 ∈ bandPanelA ++ bandPanelB := by
  decide +kernel

def bandRowA268900_design :
    CheckedDesign 210000 26 150 138 2000000 :=
  screenA268900Block00000_16384.toCheckedDesign rfl rfl rfl rfl balancedTailMicros_holds balancedGain150_eq_node
    screenA268900CutBounds_nonneg.1 screenA268900CutBounds_nonneg.2.1
    screenA268900CutBounds_nonneg.2.2.1 screenA268900CutBounds_nonneg.2.2.2

theorem bandRowA268900_margin : (bandRowA268900_design).BelowMillionths 18970 :=
  screenA268900Bound_lt_millionths

theorem band_row_A268900_upper {N : ℕ} (hN : 10^6 ≤ N) :
    batchMinimax N 268900 2 (1/2) < (18970:ℝ)/10^6 :=
  bandRowA268900.risk_upper_of_checked_design bandRowA268900_mem hN
    (bandRowA268900_design) (bandRowA268900_margin)

theorem band_row_A268900 {N : ℕ} (hN : 10^6 ≤ N) :
    batchMinimax N 268900 2 (1/2) < (18970:ℝ)/10^6 ∧
    (19171:ℝ)/1000000 < batchMinimax N 336125 1 (1/2) ∧
    (19644:ℝ)/1000000 < batchMinimax N 268900 1 (1/2) := by
  refine ⟨band_row_A268900_upper hN, ?_, ?_⟩
  · rw [batch_fixed N _ (1/2)]
    exact QuadCheck.fixedRiskPanelA268900 (N:=N) (by omega)
  · rw [batch_fixed N _ (1/2)]
    exact QuadCheck.fixedRiskEqual268900 (N:=N) (by omega)

end
end V8.RealModel