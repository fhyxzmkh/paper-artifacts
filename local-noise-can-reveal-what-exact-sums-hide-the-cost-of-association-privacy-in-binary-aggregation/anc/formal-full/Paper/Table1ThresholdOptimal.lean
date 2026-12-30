import Paper.IntegerThresholdRisk
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Paper

open ScalarRisk

structure Table1ThresholdChoice where
  columns : ℕ
  budget : ℕ
  level : ℕ
  tailCount : ℕ
  scoreNumerator : ℕ

def table1ThresholdChoice : Fin 6 → Table1ThresholdChoice :=
  ![⟨17, 1, 10, 41226, 194480⟩,
    ⟨17, 2, 11, 21778, 136136⟩,
    ⟨17, 4, 12, 9402, 74256⟩,
    ⟨129, 1, 67, 246655159666128684986662764305916963706, 2903883843472254052446939626795632545600⟩,
    ⟨129, 2, 69, 163796314264154798503321642382424375706, 2410555025463578759076893254728068983200⟩,
    ⟨129, 4, 74, 38335332205679569098907881460517026906, 876496834106993956036101556291385097600⟩]

private theorem table1_threshold_counts (i : Fin 6) :
    thresholdTailCount (table1ThresholdChoice i).columns (table1ThresholdChoice i).level =
      (table1ThresholdChoice i).tailCount := by
  fin_cases i
  · change thresholdTailCount 17 10 = 41226
    unfold thresholdTailCount
    rw [show 17+1 = 10+8 by decide, ← thresholdTailBlock_eq 17 10 8,
      Nat.choose_eq_factorial_div_factorial (show 10 ≤ 17 by decide)]
    decide +kernel
  · change thresholdTailCount 17 11 = 21778
    unfold thresholdTailCount
    rw [show 17+1 = 11+7 by decide, ← thresholdTailBlock_eq 17 11 7,
      Nat.choose_eq_factorial_div_factorial (show 11 ≤ 17 by decide)]
    decide +kernel
  · change thresholdTailCount 17 12 = 9402
    unfold thresholdTailCount
    rw [show 17+1 = 12+6 by decide, ← thresholdTailBlock_eq 17 12 6,
      Nat.choose_eq_factorial_div_factorial (show 12 ≤ 17 by decide)]
    decide +kernel
  · change thresholdTailCount 129 67 = 246655159666128684986662764305916963706
    unfold thresholdTailCount
    rw [show 129+1 = 67+63 by decide, ← thresholdTailBlock_eq 129 67 63,
      Nat.choose_eq_factorial_div_factorial (show 67 ≤ 129 by decide)]
    decide +kernel
  · change thresholdTailCount 129 69 = 163796314264154798503321642382424375706
    unfold thresholdTailCount
    rw [show 129+1 = 69+61 by decide, ← thresholdTailBlock_eq 129 69 61,
      Nat.choose_eq_factorial_div_factorial (show 69 ≤ 129 by decide)]
    decide +kernel
  · change thresholdTailCount 129 74 = 38335332205679569098907881460517026906
    unfold thresholdTailCount
    rw [show 129+1 = 74+56 by decide, ← thresholdTailBlock_eq 129 74 56,
      Nat.choose_eq_factorial_div_factorial (show 74 ≤ 129 by decide)]
    decide +kernel

private theorem table1_threshold_score_numerator (i : Fin 6) :
    (table1ThresholdChoice i).level*(table1ThresholdChoice i).columns.choose (table1ThresholdChoice i).level =
      (table1ThresholdChoice i).scoreNumerator := by
  fin_cases i
  · change 10 * (17 : ℕ).choose 10 = 194480
    rw [Nat.choose_eq_factorial_div_factorial (show 10 ≤ 17 by decide)]
    decide +kernel
  · change 11 * (17 : ℕ).choose 11 = 136136
    rw [Nat.choose_eq_factorial_div_factorial (show 11 ≤ 17 by decide)]
    decide +kernel
  · change 12 * (17 : ℕ).choose 12 = 74256
    rw [Nat.choose_eq_factorial_div_factorial (show 12 ≤ 17 by decide)]
    decide +kernel
  · change 67 * (129 : ℕ).choose 67 = 2903883843472254052446939626795632545600
    rw [Nat.choose_eq_factorial_div_factorial (show 67 ≤ 129 by decide)]
    decide +kernel
  · change 69 * (129 : ℕ).choose 69 = 2410555025463578759076893254728068983200
    rw [Nat.choose_eq_factorial_div_factorial (show 69 ≤ 129 by decide)]
    decide +kernel
  · change 74 * (129 : ℕ).choose 74 = 876496834106993956036101556291385097600
    rw [Nat.choose_eq_factorial_div_factorial (show 74 ≤ 129 by decide)]
    decide +kernel

private theorem table1_threshold_bracket_arithmetic (i : Fin 6) :
    let c := table1ThresholdChoice i
    2*(c.level : ℝ)-2-c.columns ≤
      thresholdScoreFromCounts c.columns c.tailCount c.scoreNumerator ((2.7182818283 : ℝ)^c.budget) ∧
    thresholdScoreFromCounts c.columns c.tailCount c.scoreNumerator ((2.7182818286 : ℝ)^c.budget) ≤
      2*(c.level : ℝ)-c.columns := by
  fin_cases i <;> norm_num [table1ThresholdChoice,thresholdScoreFromCounts]

theorem table1_threshold_mean_bracket (i : Fin 6) :
    let c := table1ThresholdChoice i
    2*(c.level : ℝ)-2-c.columns ≤ integerThresholdMeanScore c.columns (Real.exp c.budget) c.level ∧
      integerThresholdMeanScore c.columns (Real.exp c.budget) c.level ≤ 2*(c.level : ℝ)-c.columns := by
  let c := table1ThresholdChoice i
  have hk : c.level ≤ c.columns+1 := by fin_cases i <;> decide +kernel
  have hR : 1 ≤ Real.exp (c.budget : ℝ) := Real.one_le_exp_iff.2 (by positivity)
  have hExp : (2.7182818283 : ℝ)^c.budget ≤ Real.exp (c.budget : ℝ) ∧
      Real.exp (c.budget : ℝ) ≤ (2.7182818286 : ℝ)^c.budget := by
    rw [show (c.budget : ℝ) = (c.budget : ℝ)*1 by ring,Real.exp_natCast_mul]
    exact ⟨pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _,
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _⟩
  have hLo₀ : 1 ≤ (2.7182818283 : ℝ)^c.budget := one_le_pow₀ (by norm_num)
  have hLo := thresholdScoreFromCounts_mono c.columns c.tailCount c.scoreNumerator hLo₀ hExp.1
  have hHi := thresholdScoreFromCounts_mono c.columns c.tailCount c.scoreNumerator hR hExp.2
  have h : integerThresholdMeanScore c.columns (Real.exp (c.budget : ℝ)) c.level =
      thresholdScoreFromCounts c.columns c.tailCount c.scoreNumerator (Real.exp (c.budget : ℝ)) := by
    rw [integerThresholdMeanScore_eq_tail hk,show thresholdTailCount c.columns c.level = c.tailCount from
      table1_threshold_counts i,show c.level*c.columns.choose c.level = c.scoreNumerator from
      table1_threshold_score_numerator i]
    rfl
  rcases table1_threshold_bracket_arithmetic i with ⟨h₁,h₂⟩
  dsimp only
  rw [show integerThresholdMeanScore (table1ThresholdChoice i).columns
      (Real.exp ((table1ThresholdChoice i).budget : ℝ)) (table1ThresholdChoice i).level =
      thresholdScoreFromCounts c.columns c.tailCount c.scoreNumerator (Real.exp (c.budget : ℝ)) from h]
  exact ⟨h₁.trans hLo,hHi.trans h₂⟩

theorem table1_threshold_score_optimal (i : Fin 6) (j : ℕ) :
    let c := table1ThresholdChoice i
    integerThresholdMeanScore c.columns (Real.exp c.budget) j ≤
      integerThresholdMeanScore c.columns (Real.exp c.budget) c.level := by
  dsimp only
  exact integerThresholdMeanScore_optimal_of_bracket (Real.one_le_exp_iff.2 (by positivity))
    (table1ThresholdChoice i).level j (table1_threshold_mean_bracket i).1 (table1_threshold_mean_bracket i).2

theorem table1_threshold_cut_values (i : Fin 6) :
    2*(table1ThresholdChoice i).level-(table1ThresholdChoice i).columns =
      (![3,5,7,5,9,19] : Fin 6 → ℕ) i := by
  fin_cases i <;> decide +kernel

/-- The six displayed Table 1 thresholds maximize the common gain over
every integer threshold. Their gains are strictly positive. -/
theorem table1_threshold_gain_optimal (i : Fin 6) (j : ℕ)
    (t : Fin (table1ThresholdChoice i).columns) :
    let c := table1ThresholdChoice i
    0 < (tableThresholdMask c.columns c.budget c.level).gain t ∧
      (tableThresholdMask c.columns c.budget j).gain t ≤
        (tableThresholdMask c.columns c.budget c.level).gain t := by
  let c := table1ThresholdChoice i
  have hT : 0 < (c.columns : ℝ) := by fin_cases i <;> norm_num [c,table1ThresholdChoice]
  have hLower : 0 < 2*(c.level : ℝ)-2-c.columns := by
    fin_cases i <;> norm_num [c,table1ThresholdChoice]
  dsimp only
  simp only [tableThresholdMask_gain]
  exact ⟨div_pos (hLower.trans_le (table1_threshold_mean_bracket i).1) hT,
    div_le_div_of_nonneg_right (table1_threshold_score_optimal i j) hT.le⟩

theorem table1_threshold_pureLDP (i : Fin 6) :
    let c := table1ThresholdChoice i
    PureLDP (tableThresholdMask c.columns c.budget c.level).channel c.budget :=
  integerThresholdMask_pureLDP (by positivity) _

theorem table1_threshold_loss_optimal (i : Fin 6) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (x : Matrix n (table1ThresholdChoice i).columns) (t : Fin (table1ThresholdChoice i).columns)
    (hj : 0 < (tableThresholdMask (table1ThresholdChoice i).columns (table1ThresholdChoice i).budget j).gain t) :
    let c := table1ThresholdChoice i
    tableThresholdLoss c.budget c.level x t ≤ tableThresholdLoss c.budget j x t := by
  let c := table1ThresholdChoice i
  have hT : 0 < c.columns := by fin_cases i <;> decide +kernel
  obtain ⟨hg,hgain⟩ := table1_threshold_gain_optimal i j t
  dsimp only
  rw [tableThresholdLoss_eq_factor hn hT x t hg,tableThresholdLoss_eq_factor hn hT x t hj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold directInversionErrorFactor
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_right (one_div_le_one_div_of_le (pow_pos hj _) (pow_le_pow_left₀ hj.le hgain _)) _

end Paper


