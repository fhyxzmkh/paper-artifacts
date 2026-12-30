import Paper.Table1AccuracyHalf65Rows
import Paper.Table1AccuracyHalf65Budget4Sample10000
import Paper.Table1AccuracyThreshold17Rows
import Paper.Table3Verified
import Paper.FiniteCounterexampleRisk

set_option autoImplicit false

namespace Paper

attribute [local irreducible] originalTable1Accuracy

/-- The finite comparisons stated in the introduction and results narrative. -/
theorem finiteNarrative_verified :
    (∀ n ∈ ({100, 1000, 10000} : Finset ℕ),
      originalTable1Accuracy
        (halfCubeMask (ε := ((4 : ℕ) : ℝ)) (Nat.cast_nonneg 4) (show Odd 65 by decide)) (n/2)
        (table1TypicalLeft 65) (table1TypicalRight 65) ∈ Set.Ioo 0.6395 0.6405) ∧
    (originalTable1Accuracy
      (integerThresholdMask 17 (Real.exp ((2 : ℕ) : ℝ))
        (Real.one_le_exp_iff.2 (Nat.cast_nonneg 2)) 11) ((1000 : ℕ)/2)
      (table1TypicalLeft 17) (table1TypicalRight 17) ∈ Set.Ioo 0.5295 0.5305) ∧
    (∀ i : Fin 5, ExactTable3Verified i) ∧
    (exactTable3 (0 : Fin 5)).feedbackBits = 11 ∧
    (exactTable3 (4 : Fin 5)).feedbackBits = 582 ∧
    jointRisk 2 FiniteCounterexample.channel < coordinateRisk 2 FiniteCounterexample.channel := by
  refine ⟨?_, ?_, exactTable3_verified, by decide, by decide,
    FiniteCounterexample.strict_joint_advantage⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · have h := table1Half65Budget4Sample100_accuracy_rounding
      exact ⟨(by norm_num : (0.6395 : ℝ) < 12797/20000).trans h.1,
        h.2.trans (by norm_num : (12799/20000 : ℝ) < 0.6405)⟩
    · have h := table1Half65Budget4Sample1000_accuracy_rounding
      exact ⟨(by norm_num : (0.6395 : ℝ) < 12791/20000).trans h.1,
        h.2.trans (by norm_num : (12793/20000 : ℝ) < 0.6405)⟩
    · have h := table1Half65Budget4Sample10000_accuracy_rounding
      exact ⟨(by norm_num : (0.6395 : ℝ) < 12791/20000).trans h.1,
        h.2.trans (by norm_num : (12793/20000 : ℝ) < 0.6405)⟩
  · have h := table1Threshold17Budget2Sample1000_accuracy_rounding
    exact ⟨(by norm_num : (0.5295 : ℝ) < 10591/20000).trans h.1,
      h.2.trans (by norm_num : (10593/20000 : ℝ) < 0.5305)⟩

end Paper