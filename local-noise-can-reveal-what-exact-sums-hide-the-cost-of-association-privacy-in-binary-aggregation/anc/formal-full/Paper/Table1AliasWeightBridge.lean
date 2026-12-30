import Paper.Table1AliasIntegerBridge
import Paper.Table1ThresholdWeights
import Paper.Table2IntegerData

set_option autoImplicit false

namespace Paper

/-- Convert the rational majorant into a common-denominator row weight. -/
theorem table1ThresholdBlockWeight_le_aliasUpperMass (d : Table1ThresholdWeights) {a b : ℕ}
    (hd : a+b = d.dimension) {R : ℝ}
    (hLd : 0 < d.ratioLowerDenominator) (hUd : 0 < d.ratioUpperDenominator)
    (hL : 1 ≤ d.lowerRatio) (hLo : d.lowerRatio ≤ R) (hHi : R ≤ d.upperRatio)
    (z : Table1BlockCounts a b) :
    table1BlockWeight d.dimension a b (table1ThresholdDensity d.dimension R d.cutoffCount) z ≤
      d.aliasUpperMass a b z.1.val z.2.val := by
  have hld : (d.ratioLowerDenominator : ℝ) ≠ 0 := by exact_mod_cast hLd.ne'
  have hud : (d.ratioUpperDenominator : ℝ) ≠ 0 := by exact_mod_cast hUd.ne'
  let lo : ℕ := 2^d.dimension-d.highCount
  let high : Prop := d.cutoffCount ≤ z.1.val+z.2.val
  have hD : (d.aliasUpperDenominator : ℝ) =
      ((lo : ℝ)+(d.highCount : ℝ)*d.lowerRatio)*d.ratioLowerDenominator*d.ratioUpperDenominator := by
    change ((d.ratioUpperDenominator*(lo*d.ratioLowerDenominator+d.highCount*d.ratioLowerNumerator) : ℕ) : ℝ) = _
    push_cast
    unfold Table1ThresholdWeights.lowerRatio
    field_simp [hld]
  have hC : (d.aliasUpperNumerator a b z.1.val z.2.val : ℝ) =
      ((a.choose z.1.val : ℝ)*(b.choose z.2.val : ℝ)*
        (if high then d.upperRatio else 1))*d.ratioLowerDenominator*d.ratioUpperDenominator := by
    unfold Table1ThresholdWeights.aliasUpperNumerator Table1ThresholdWeights.upperRatio high
    split_ifs <;> push_cast <;> field_simp [hud]
  refine (table1ThresholdBlockWeight_le d hd hL hLo hHi z).trans_eq ?_
  rw [Table1ThresholdWeights.aliasUpperMass, hC, hD,
    mul_div_mul_right _ _ hud, mul_div_mul_right _ _ hld]

/-- The repaired density supplies the exact two-block row probabilities. -/
theorem table1PairwiseBlockWeight_eq (d : Table2IntegerData) {a b : ℕ}
    (z : Table1BlockCounts a b) :
    table1BlockWeight d.columns a b d.density z =
      (Table1AliasInteger.pairNumerator d.columns a b d.densityNumerator z.1.val z.2.val : ℝ) /
        (d.denominator*2^d.columns : ℕ) := by
  simp only [table1BlockWeight, Table2IntegerData.density, Table1AliasInteger.pairNumerator,
    ← Nat.choose_eq_fast_choose, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_assoc, div_div, mul_div_assoc]

/-- Rounding a repaired row probability down gives the packed lower word. -/
theorem table1PairwiseLowerWord_le (d : Table2IntegerData) {a b : ℕ}
    (hd : 0 < d.denominator) (p : ℕ) (z : Table1BlockCounts a b) :
    ((2^p * a.choose z.1.val * b.choose z.2.val *
      d.densityNumerator (d.columns-(z.1.val+z.2.val)) / (d.denominator*2^d.columns) : ℕ) : ℝ) /
        (2 : ℝ)^p ≤ table1BlockWeight d.columns a b d.density z := by
  let C := a.choose z.1.val * b.choose z.2.val * d.densityNumerator (d.columns-(z.1.val+z.2.val))
  let D := d.denominator*2^d.columns
  have hD : 0 < (D : ℝ) := by exact_mod_cast Nat.mul_pos hd (by positivity)
  have hp : 0 < (2 : ℝ)^p := by positivity
  rw [table1PairwiseBlockWeight_eq,Table1AliasInteger.pairNumerator, ← Nat.choose_eq_fast_choose]
  change (((2^p * a.choose z.1.val * b.choose z.2.val *
      d.densityNumerator (d.columns-(z.1.val+z.2.val)) / D : ℕ) : ℝ) /
        (2 : ℝ)^p ≤ (C : ℝ)/D)
  have hs : 2^p * a.choose z.1.val * b.choose z.2.val *
      d.densityNumerator (d.columns-(z.1.val+z.2.val)) = 2^p*C := by simp only [C, Nat.mul_assoc]
  rw [hs]
  apply (div_le_iff₀ hp).2
  rw [div_mul_eq_mul_div, mul_comm (C : ℝ)]
  apply (le_div_iff₀ hD).2
  exact_mod_cast Nat.div_mul_le_self (2^p*C) D

end Paper