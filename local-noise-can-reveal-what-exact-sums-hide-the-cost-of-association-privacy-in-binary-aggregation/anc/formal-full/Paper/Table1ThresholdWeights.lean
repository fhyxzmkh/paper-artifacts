import Paper.Table1PackedRows
import Paper.Table1ThresholdProbability

set_option autoImplicit false

namespace Paper

open scoped BigOperators

theorem table1ThresholdLevelDenom_split (d : Table1ThresholdWeights) (R : ℝ) :
    integerThresholdLevelDenom d.dimension R d.cutoffCount =
      ((2^d.dimension-d.highCount : ℕ) : ℝ)+(d.highCount : ℝ)*R := by
  have hHigh : (d.highCount : ℝ) =
      ∑ i : Fin (d.dimension+1), if d.cutoffCount ≤ i.val then (d.dimension.choose i.val : ℝ) else 0 := by
    rw [d.highCount_eq_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hAll : (∑ i : Fin (d.dimension+1), (d.dimension.choose i.val : ℝ)) = (2 : ℝ)^d.dimension := by
    exact_mod_cast (show (∑ i : Fin (d.dimension+1), d.dimension.choose i.val) = 2^d.dimension by
      rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_choose])
  have h (i : Fin (d.dimension+1)) :
      (d.dimension.choose i.val : ℝ) * integerThresholdLevelWeight R d.cutoffCount i =
      (d.dimension.choose i.val : ℝ) +
      (if d.cutoffCount ≤ i.val then (d.dimension.choose i.val : ℝ) else 0)*(R-1) := by
    by_cases hi : d.cutoffCount ≤ i.val
    · simp only [integerThresholdLevelWeight, ite_eq_left hi]
      ring
    · simp [integerThresholdLevelWeight, hi]
  unfold integerThresholdLevelDenom
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hHigh, hAll, Nat.cast_sub d.highCount_le]
  push_cast
  ring

theorem table1ThresholdBlockWeight_eq {d : Table1ThresholdWeights} {R : ℝ}
    {a b : ℕ} (hDim : a+b = d.dimension) (z : Table1BlockCounts a b) :
    table1BlockWeight d.dimension a b (table1ThresholdDensity d.dimension R d.cutoffCount) z =
      (a.choose z.1.val : ℝ) * (b.choose z.2.val : ℝ) *
        (if d.cutoffCount ≤ z.1.val+z.2.val then R else 1) /
        (((2^d.dimension-d.highCount : ℕ) : ℝ)+(d.highCount : ℝ)*R) := by
  have hn : z.1.val+z.2.val ≤ d.dimension := by
    have ha := Nat.le_of_lt_succ z.1.isLt
    have hb := Nat.le_of_lt_succ z.2.isLt
    omega
  unfold table1BlockWeight table1ThresholdDensity
  simp only [Nat.sub_sub_self hn, table1ThresholdLevelDenom_split]
  have hT : (2 : ℝ)^d.dimension ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp


noncomputable def Table1ThresholdWeights.lowerRatio (d : Table1ThresholdWeights) : ℝ :=
  (d.ratioLowerNumerator : ℝ)/d.ratioLowerDenominator

noncomputable def Table1ThresholdWeights.upperRatio (d : Table1ThresholdWeights) : ℝ :=
  (d.ratioUpperNumerator : ℝ)/d.ratioUpperDenominator

private theorem table1ThresholdDenom_pos (d : Table1ThresholdWeights) {R : ℝ} (hR : 1 ≤ R) :
    0 < ((2^d.dimension-d.highCount : ℕ) : ℝ)+(d.highCount : ℝ)*R := by
  rw [Nat.cast_sub d.highCount_le]
  push_cast
  have hPow : 0 < (2 : ℝ)^d.dimension := by positivity
  have hm := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) d.highCount)
  linarith only [hm,hPow]


theorem table1ThresholdBlockWeight_le (d : Table1ThresholdWeights) {a b : ℕ}
    (hd : a+b = d.dimension) {R : ℝ} (hL : 1 ≤ d.lowerRatio)
    (hLo : d.lowerRatio ≤ R) (hHi : R ≤ d.upperRatio) (z : Table1BlockCounts a b) :
    table1BlockWeight d.dimension a b (table1ThresholdDensity d.dimension R d.cutoffCount) z ≤
      (a.choose z.1.val : ℝ) * (b.choose z.2.val : ℝ) *
        (if d.cutoffCount ≤ z.1.val+z.2.val then d.upperRatio else 1) /
        (((2^d.dimension-d.highCount : ℕ) : ℝ)+(d.highCount : ℝ)*d.lowerRatio) := by
  rw [table1ThresholdBlockWeight_eq hd]
  have hnum : 0 ≤ (a.choose z.1.val : ℝ) * (b.choose z.2.val : ℝ) *
      (if d.cutoffCount ≤ z.1.val+z.2.val then d.upperRatio else 1) := by
    split
    · exact mul_nonneg (by positivity) ((by norm_num : (0 : ℝ) ≤ 1).trans (hL.trans (hLo.trans hHi)))
    · positivity
  refine (div_le_div_of_nonneg_right ?_ (table1ThresholdDenom_pos d (hL.trans hLo)).le).trans
    (div_le_div_of_nonneg_left hnum (table1ThresholdDenom_pos d hL) ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    split
    · exact hHi
    · rfl
  · gcongr

end Paper

