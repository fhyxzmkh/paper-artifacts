import Paper.Table1AccuracyThreshold17Rows
import Paper.Table1AccuracyThreshold129Rows
import Paper.Table1ThresholdOptimal
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxRecDepth 10000
namespace D1Review
open Paper

/-- Same six dimensions, budgets and optimal cutoffs as in table1_threshold_loss_optimal. -/
noncomputable def accuracy (i : Fin 6) : ℝ :=
  let c := table1ThresholdChoice i
  originalTable1Accuracy (tableThresholdMask c.columns c.budget c.level)
    ((1000 : ℕ) / 2) (table1TypicalLeft c.columns) (table1TypicalRight c.columns)

private theorem widen {l u a : ℝ} (hl : 10053/20000 ≤ l) (hu : u ≤ 53/100)
    (h : l < a ∧ a < u) : 10053/20000 < a ∧ a < 53/100 :=
  ⟨hl.trans_lt h.1, h.2.trans_le hu⟩

theorem all_six (i : Fin 6) :
    (10053/20000 : ℝ) < accuracy i ∧ accuracy i < 53/100 := by
  fin_cases i
  · exact widen (h := table1Threshold17Budget1Sample1000_accuracy_rounding)
      (by norm_num) (by norm_num)
  · exact widen (h := table1Threshold17Budget2Sample1000_accuracy_rounding)
      (by norm_num) (by norm_num)
  · exact widen (h := table1Threshold17Budget4Sample1000_accuracy_rounding)
      (by norm_num) (by norm_num)
  · exact widen (h := table1Threshold129Budget1Sample1000_accuracy_rounding)
      (by norm_num) (by norm_num)
  · exact widen (h := table1Threshold129Budget2Sample1000_accuracy_rounding)
      (by norm_num) (by norm_num)
  · exact widen (h := table1Threshold129Budget4Sample1000_accuracy_rounding)
      (by norm_num) (by norm_num)

noncomputable def milli (x : ℝ) : ℤ := ⌊1000*x + 1/2⌋

private theorem display {a : ℝ} (h : 10053/20000 < a ∧ a < 53/100) :
    503 ≤ milli a ∧ milli a ≤ 530 := by
  constructor
  · apply Int.le_floor.mpr
    norm_num
    linarith only [h.1]
  · have h' : milli a < 531 := by
      apply Int.floor_lt.mpr
      norm_num
      linarith only [h.2]
    omega

private theorem low_display {a : ℝ} (h : 10053/20000 < a ∧ a < 2011/4000) :
    milli a = 503 := by
  apply Int.floor_eq_iff.mpr
  norm_num
  constructor <;> linarith only [h.1, h.2]

private theorem high_display {a : ℝ} (h : 10591/20000 < a ∧ a < 10593/20000) :
    milli a = 530 := by
  apply Int.floor_eq_iff.mpr
  norm_num
  constructor <;> linarith only [h.1, h.2]

/-- Exact minimum and maximum of the six displayed thousandths, with witnesses. -/
theorem displayed_range :
    (∀ i : Fin 6, 503 ≤ milli (accuracy i) ∧ milli (accuracy i) ≤ 530) ∧
    milli (accuracy 3) = 503 ∧ milli (accuracy 1) = 530 := by
  refine ⟨fun i => display (all_six i), ?_, ?_⟩
  · exact low_display (a := accuracy 3) table1Threshold129Budget1Sample1000_accuracy_rounding
  · exact high_display (a := accuracy 1) table1Threshold17Budget2Sample1000_accuracy_rounding

#print axioms all_six
#print axioms displayed_range
#print axioms Paper.table1Threshold129Budget1_below_exact_display_lower
#print axioms Paper.table1_threshold_loss_optimal
end D1Review

