import Paper.Table1ThresholdWeights

set_option autoImplicit false

namespace Paper

private theorem nat_div_cast_scaled_le (n d p : ℕ) (hd : 0 < d) :
    ((n/d : ℕ) : ℝ)/(2 : ℝ)^p ≤ (n : ℝ)/(d*(2 : ℝ)^p) := by
  rw [← div_div]
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < (2 : ℝ)^p)).2
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).2
  exact_mod_cast Nat.div_mul_le_self n d

theorem table1ThresholdLowerWord_le (d : Table1ThresholdWeights) {a b : ℕ}
    (hd : a+b = d.dimension) {R : ℝ}
    (hLden : 0 < d.ratioLowerDenominator) (hUden : 0 < d.ratioUpperDenominator)
    (hL : 1 ≤ d.lowerRatio) (hLo : d.lowerRatio ≤ R) (hHi : R ≤ d.upperRatio)
    (p : ℕ) (z : Table1BlockCounts a b) :
    (d.lowerWord p a b z.1.val z.2.val : ℝ)/(2 : ℝ)^p ≤
      table1BlockWeight d.dimension a b (table1ThresholdDensity d.dimension R d.cutoffCount) z := by
  let C : ℝ := (a.choose z.1.val : ℝ)*(b.choose z.2.val : ℝ)
  let lo := 2^d.dimension-d.highCount
  let hi := d.highCount
  let DU := lo*d.ratioUpperDenominator+hi*d.ratioUpperNumerator
  have hPos (h : ℝ) (hh : 1 ≤ h) : 0 < (lo : ℝ)+(hi : ℝ)*h := by
    dsimp [lo,hi]
    rw [Nat.cast_sub d.highCount_le]
    push_cast
    have hPow : 0 < (2 : ℝ)^d.dimension := by positivity
    have hp := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d.highCount)
    linarith only [hPow,hp]
  have hUdenR : 0 < (d.ratioUpperDenominator : ℝ) := by exact_mod_cast hUden
  have hLdenR : 0 < (d.ratioLowerDenominator : ℝ) := by exact_mod_cast hLden
  have hDU_eq : (DU : ℝ) = ((lo : ℝ)+(hi : ℝ)*d.upperRatio)*d.ratioUpperDenominator := by
    unfold DU Table1ThresholdWeights.upperRatio
    push_cast
    field_simp
  have hDU : 0 < DU := by
    have hDR : 0 < (DU : ℝ) := hDU_eq.symm ▸ mul_pos (hPos _ (hL.trans (hLo.trans hHi))) hUdenR
    exact_mod_cast hDR
  let high := d.cutoffCount ≤ z.1.val+z.2.val
  have hNonneg : 0 ≤ C*(if high then d.lowerRatio else 1) := by
    dsimp only [C,high]
    split
    · exact mul_nonneg (by positivity) (by linarith only [hL])
    · positivity
  have hRhi : (lo : ℝ)+(hi : ℝ)*R ≤ (lo : ℝ)+(hi : ℝ)*d.upperRatio := by gcongr
  have hRow : C*(if high then d.lowerRatio else 1)/((lo : ℝ)+(hi : ℝ)*d.upperRatio) ≤
      table1BlockWeight d.dimension a b (table1ThresholdDensity d.dimension R d.cutoffCount) z := by
    rw [table1ThresholdBlockWeight_eq hd]
    apply (div_le_div_of_nonneg_left hNonneg (hPos _ (hL.trans hLo)) hRhi).trans
    apply div_le_div_of_nonneg_right _ (hPos _ (hL.trans hLo)).le
    apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
    dsimp only [high]
    split
    · exact hLo
    · rfl
  apply le_trans ?_ hRow
  have hE : d.lowerWord p a b z.1.val z.2.val =
      if high then
        (2^p * a.choose z.1.val * b.choose z.2.val * d.ratioUpperDenominator * d.ratioLowerNumerator) /
          (DU*d.ratioLowerDenominator)
      else (2^p * a.choose z.1.val * b.choose z.2.val * d.ratioUpperDenominator)/DU := by
    simp only [Table1ThresholdWeights.lowerWord, ← Nat.choose_eq_fast_choose, high, DU, lo, hi]
  rw [hE]
  split_ifs
  · refine (nat_div_cast_scaled_le _ _ p (Nat.mul_pos hDU hLden)).trans_eq ?_
    dsimp only [C]
    push_cast
    rw [hDU_eq]
    unfold Table1ThresholdWeights.lowerRatio
    field_simp [hUdenR.ne', hLdenR.ne',
      (hPos _ (hL.trans (hLo.trans hHi))).ne', (pow_ne_zero p (by norm_num : (2 : ℝ) ≠ 0))]
  · refine (nat_div_cast_scaled_le _ _ p hDU).trans_eq ?_
    dsimp only [C]
    push_cast
    rw [hDU_eq]
    field_simp [hUdenR.ne', (hPos _ (hL.trans (hLo.trans hHi))).ne',
      (pow_ne_zero p (by norm_num : (2 : ℝ) ≠ 0))]

end Paper

