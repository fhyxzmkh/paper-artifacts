import Paper.Table1AliasIntegerKernel
import Paper.Table1AliasThreshold17First

open scoped BigOperators

set_option autoImplicit false

namespace Paper

theorem Table1ThresholdWeights.aliasUpperDenominator_eq_kernel (d : Table1ThresholdWeights) :
    d.aliasUpperDenominator = Table1AliasInteger.thresholdDenominator d.dimension d.cutoffCount
      d.ratioLowerNumerator d.ratioLowerDenominator d.ratioUpperDenominator := by
  rfl

theorem Table1ThresholdWeights.aliasUpperNumerator_eq_kernel (d : Table1ThresholdWeights)
    (a b i j : ℕ) :
    d.aliasUpperNumerator a b i j = Table1AliasInteger.thresholdNumerator a b d.cutoffCount
      d.ratioLowerDenominator d.ratioUpperNumerator d.ratioUpperDenominator i j := by
  simp only [aliasUpperNumerator, Table1AliasInteger.thresholdNumerator, Nat.choose_eq_fast_choose]

theorem Table1ThresholdWeights.aliasUpperMass_eq_kernel (d : Table1ThresholdWeights)
    (a b i j : ℕ) :
    d.aliasUpperMass a b i j =
      (Table1AliasInteger.thresholdNumerator a b d.cutoffCount
        d.ratioLowerDenominator d.ratioUpperNumerator d.ratioUpperDenominator i j : ℝ) /
      Table1AliasInteger.thresholdDenominator d.dimension d.cutoffCount d.ratioLowerNumerator
        d.ratioLowerDenominator d.ratioUpperDenominator := by
  rw [aliasUpperMass, aliasUpperNumerator_eq_kernel, aliasUpperDenominator_eq_kernel]

theorem table1AxisMomentNumerator_first_eq_kernel {a b : ℕ} (C : ℕ → ℕ → ℕ) (A B : ℕ) :
    table1AxisMomentNumerator (fun z : Table1BlockCounts a b => C z.1.val z.2.val)
      (fun z => z.1.val) a A B = Table1AliasInteger.firstMoment a b C A B := by
  rw [table1AxisMomentNumerator, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul]
  rfl

theorem table1AxisMomentNumerator_second_eq_kernel {a b : ℕ} (C : ℕ → ℕ → ℕ) (A B : ℕ) :
    table1AxisMomentNumerator (fun z : Table1BlockCounts a b => C z.1.val z.2.val)
      (fun z => z.2.val) b A B = Table1AliasInteger.secondMoment a b C A B := by
  rw [table1AxisMomentNumerator, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rfl

end Paper