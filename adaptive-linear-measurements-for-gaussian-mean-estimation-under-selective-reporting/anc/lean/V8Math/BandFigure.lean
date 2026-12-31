import V8Math.BandPanelAssembly

set_option autoImplicit false
set_option maxRecDepth 5000
namespace V8.RealModel
noncomputable section

structure BandFigureStep where
  firstBudget : ℕ
  lastBudget : ℕ
  fixedLowerMillionths : ℕ
  adaptiveUpperMillionths : ℕ
  deriving DecidableEq

/-- Horizontal steps transcribed from Figure 1. Budgets are in queries and
risk ordinates are in millionths, including the ordinate offset of 17000. -/
def bandFigureSteps : List BandFigureStep := [
  ⟨100000,101300,21987,21378⟩,
  ⟨101300,102700,21951,21342⟩,
  ⟨102700,104000,21917,21307⟩,
  ⟨104000,106600,21852,21272⟩,
  ⟨106600,109300,21786,21204⟩,
  ⟨109300,111900,21725,21138⟩,
  ⟨111900,114500,21666,21075⟩,
  ⟨114500,118500,21577,21013⟩,
  ⟨118500,121100,21521,20924⟩,
  ⟨121100,125000,21441,20864⟩,
  ⟨125000,130300,21336,20781⟩,
  ⟨130300,135500,21237,20676⟩,
  ⟨135500,142000,21121,20577⟩,
  ⟨142000,148300,21014,20459⟩,
  ⟨148300,156000,20891,20351⟩,
  ⟨156000,165100,20754,20225⟩,
  ⟨165100,175400,20610,20088⟩,
  ⟨175400,185700,20476,19943⟩,
  ⟨185700,198400,20323,19810⟩,
  ⟨198400,213700,20153,19651⟩,
  ⟨213700,230300,19985,19480⟩,
  ⟨230300,247400,19826,19314⟩,
  ⟨247400,268900,19644,19151⟩,
  ⟨268900,294200,19451,18970⟩,
  ⟨294200,322300,19259,18781⟩,
  ⟨322300,353500,19068,18584⟩,
  ⟨353500,387000,18884,18397⟩,
  ⟨387000,433200,18659,18211⟩,
  ⟨433200,482200,18450,17987⟩,
  ⟨482200,537900,18242,17781⟩,
  ⟨537900,600000,18016,17572⟩]

def bandFigureStepFromRows (larger smaller : BandTableRow) : BandFigureStep :=
  ⟨max 100000 smaller.queries,min 600000 larger.queries,
    larger.equalBudgetLowerMillionths.getD 0,smaller.upperMillionths⟩

theorem bandFigure_matches_panel :
    bandFigureSteps = ((bandPanelA.zip bandPanelA.tail).reverse.map fun p => bandFigureStepFromRows p.1 p.2) := by
  decide +kernel

theorem bandFigure_step_gap (step : BandFigureStep) (hs : step ∈ bandFigureSteps) :
    step.adaptiveUpperMillionths < step.fixedLowerMillionths := by
  have h : bandFigureSteps.all (fun s => decide (s.adaptiveUpperMillionths < s.fixedLowerMillionths)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h step hs)

theorem bandFigure_risk_of_rows {N : ℕ} (hU : bandUpperRows N bandPanelA)
    (hL : bandEqualLowerRows N bandPanelA) {step : BandFigureStep} (hs : step ∈ bandFigureSteps)
    {m : ℕ} (hm : step.firstBudget ≤ m) (hM : m ≤ step.lastBudget) :
    batchMinimax N m 2 (1/2) < (step.adaptiveUpperMillionths:ℝ)/1000000 ∧
      (step.fixedLowerMillionths:ℝ)/1000000 < batchMinimax N m 1 (1/2) := by
  rw [bandFigure_matches_panel] at hs
  obtain ⟨⟨larger,smaller⟩,hz,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl,hs⟩ := List.of_mem_zip (List.mem_reverse.mp hz)
  have hsA := (List.tail_sublist bandPanelA).subset hs
  have hm' : smaller.queries ≤ m := (le_max_right _ _).trans hm
  have hM' : m ≤ larger.queries := hM.trans (min_le_right _ _)
  exact ⟨(batch_query_antitone N 2 (1/2) hm').trans_lt (hU smaller hsA),
    (hL larger hl).trans_le (batch_query_antitone N 1 (1/2) hM')⟩

end
end V8.RealModel