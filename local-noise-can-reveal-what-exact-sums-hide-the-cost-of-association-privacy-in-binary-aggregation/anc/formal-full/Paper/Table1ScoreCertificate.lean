import Paper.Table1PackedScore
import Paper.Table1CenteredSign

set_option autoImplicit false

namespace Paper

theorem table1ReverseScore_eq_periodic {P Q : ℕ} [NeZero P] [NeZero Q]
    (z : ZMod P × ZMod Q) :
    (table1ReverseScore z : ℝ)/2 = table1PeriodicScore (-z) := by
  unfold table1ReverseScore table1PeriodicScore table1Score
  simp only [Prod.fst_neg, Prod.snd_neg, mul_eq_zero, centeredResidue_neg_zmod_eq_zero_iff]
  by_cases hz : z.1 = 0 ∨ z.2 = 0
  · have h : centeredResidue (P : ℤ) ((-z.1).val : ℤ) *
        centeredResidue (Q : ℤ) ((-z.2).val : ℤ) = 0 := by
      simpa only [mul_eq_zero, centeredResidue_neg_zmod_eq_zero_iff] using hz
    simp only [ite_eq_left hz, h, lt_irrefl, ite_false, Nat.cast_one, zero_add]
  · have hₓ : z.1.val ≠ 0 := by
      intro h
      exact hz (Or.inl ((ZMod.val_injective P) (h.trans ZMod.val_zero.symm)))
    have hᵧ : z.2.val ≠ 0 := by
      intro h
      exact hz (Or.inr ((ZMod.val_injective Q) (h.trans ZMod.val_zero.symm)))
    have h : centeredResidue (P : ℤ) ((-z.1).val : ℤ) *
        centeredResidue (Q : ℤ) ((-z.2).val : ℤ) < 0 ↔
        (P/2+1 ≤ z.1.val ∧ z.2.val ≤ Q/2) ∨ (z.1.val ≤ P/2 ∧ Q/2+1 ≤ z.2.val) := by
      rw [mul_neg_iff]
      simp only [centeredResidue_neg_zmod_pos_iff, centeredResidue_neg_zmod_neg_iff]
      omega
    simp only [ite_eq_right hz, zero_div, add_zero]
    simp only [h]
    split_ifs <;> norm_num

end Paper

