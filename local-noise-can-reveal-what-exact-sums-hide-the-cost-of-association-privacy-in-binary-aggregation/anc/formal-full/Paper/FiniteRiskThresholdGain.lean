import Paper.IntegerThresholdRisk
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace Paper

private theorem thresholdChoose64 (k : ℕ) (hk : k ≤ 64) :
    (64 : ℕ).choose k = (64 : ℕ).factorial / (k.factorial * (64 - k).factorial) :=
  Nat.choose_eq_factorial_div_factorial hk

private theorem thresholdTail64_39 : thresholdTailCount 64 39 = 953898460459537741 := by
  have h := thresholdTailCount_compressed (m := 32) (k := 39) (by decide) (by decide)
  change thresholdTailCount 64 39 = (2^64 - (64 : ℕ).choose 32)/2 -
    ∑ j ∈ Finset.Ico 33 39, (64 : ℕ).choose j at h
  rw [h, ← thresholdTailBlock_eq 64 33 6, thresholdChoose64 32 (by decide),
    thresholdChoose64 33 (by decide)]
  decide +kernel

private theorem thresholdScore64_39 :
    integerThresholdMeanScore 64 (Real.exp 4) 39 =
      thresholdScoreFromCounts 64 953898460459537741 15640504181307165888 (Real.exp 4) := by
  have ha : 39 * (64 : ℕ).choose 39 = 15640504181307165888 := by
    rw [thresholdChoose64 39 (by decide)]
    decide +kernel
  rw [integerThresholdMeanScore_eq_tail (by decide), thresholdTail64_39, ha]
  rfl

private theorem exp_four_table_threshold_bounds :
    (2.71828182845904523534 : ℝ)^4 ≤ Real.exp 4 ∧ Real.exp 4 ≤ (2.71828182845904523538 : ℝ)^4 := by
  have he : Real.exp 4 = Real.exp 1 ^ 4 := by norm_num [← Real.exp_natCast_mul]
  rw [he]
  obtain ⟨h₀, h₁⟩ := abs_sub_le_iff.mp Real.exp_one_near_20
  constructor
  · apply pow_le_pow_left₀ (by norm_num)
    linarith only [h₁]
  · apply pow_le_pow_left₀ (Real.exp_pos _).le
    linarith only [h₀]

/-- The actual scalar gain of the threshold channel in Appendix C.2 at T=64. -/
theorem table4_threshold_gain_bounds (t : Fin 64) :
    (0.188266910572 : ℝ) ≤ (tableThresholdMask 64 4 39).gain t ∧
      (tableThresholdMask 64 4 39).gain t ≤ 0.188266910574 := by
  have hR : 1 ≤ Real.exp 4 := Real.one_le_exp_iff.2 (by norm_num)
  obtain ⟨h₁, h₂⟩ := exp_four_table_threshold_bounds
  have hLow := thresholdScoreFromCounts_mono 64 953898460459537741 15640504181307165888 (by norm_num) h₁
  have hHi := thresholdScoreFromCounts_mono 64 953898460459537741 15640504181307165888 hR h₂
  rw [tableThresholdMask_gain, show Real.exp (↑(4 : ℕ)) = Real.exp (4 : ℝ) by norm_num, thresholdScore64_39]
  constructor
  · calc
      (0.188266910572 : ℝ) ≤
          thresholdScoreFromCounts 64 953898460459537741 15640504181307165888 ((2.71828182845904523534 : ℝ)^4) / 64 := by
        norm_num [thresholdScoreFromCounts]
      _ ≤ _ := div_le_div_of_nonneg_right hLow (by norm_num)
  · calc
      _ ≤ thresholdScoreFromCounts 64 953898460459537741 15640504181307165888 ((2.71828182845904523538 : ℝ)^4) / 64 :=
        div_le_div_of_nonneg_right hHi (by norm_num)
      _ ≤ 0.188266910574 := by norm_num [thresholdScoreFromCounts]

theorem table4_threshold_optimal_integer (k : ℕ) (t : Fin 64) :
    (tableThresholdMask 64 4 k).gain t ≤ (tableThresholdMask 64 4 39).gain t := by
  obtain ⟨h₀, h₁⟩ := table4_threshold_gain_bounds t
  rw [tableThresholdMask_gain] at h₀ h₁
  rw [tableThresholdMask_gain, tableThresholdMask_gain]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact integerThresholdMeanScore_optimal_of_bracket (Real.one_le_exp_iff.2 (by norm_num))
    39 k (by norm_num at h₀ ⊢; linarith only [h₀]) (by norm_num at h₁ ⊢; linarith only [h₁])

end Paper

