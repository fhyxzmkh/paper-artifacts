import Paper.LatticeWrapCertificate
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Paper

private theorem centeredResidue_neg_zmod_formula {n : ℕ} [NeZero n] (u : ZMod n) :
    centeredResidue (n : ℤ) ((-u).val : ℤ) =
      if u.val ≤ n / 2 then -(u.val : ℤ) else (n : ℤ) - (u.val : ℤ) := by
  have hn : 0 < n := NeZero.pos n
  have hu := ZMod.val_lt u
  by_cases hz : u = 0
  · subst u
    simp only [neg_zero, ZMod.val_zero, Nat.zero_le, ite_true, Nat.cast_zero, neg_zero]
    exact centeredResidue_eq_of_mem ⟨by omega, by omega⟩
  have hv : 0 < u.val := ZMod.val_pos.mpr hz
  rw [ZMod.neg_val, ite_eq_right hz]
  simp only [Nat.cast_sub (Nat.le_of_lt hu)]
  by_cases h : u.val ≤ n / 2
  · rw [ite_eq_left h]
    have hbase : centeredResidue (n : ℤ) (-(u.val : ℤ)) = -(u.val : ℤ) :=
      centeredResidue_eq_of_mem ⟨by omega, by omega⟩
    rw [← hbase]
    simp only [centeredResidue]
    rw [show (n : ℤ) - (u.val : ℤ) + (n : ℤ) / 2 =
        (-(u.val : ℤ) + (n : ℤ) / 2) + (n : ℤ) by ring]
    rw [Int.add_emod_right]
  · rw [ite_eq_right h]
    exact centeredResidue_eq_of_mem ⟨by omega, by omega⟩

theorem centeredResidue_neg_zmod_eq_zero_iff {n : ℕ} [NeZero n] (u : ZMod n) :
    centeredResidue (n : ℤ) ((-u).val : ℤ) = 0 ↔ u = 0 := by
  rw [centeredResidue_neg_zmod_formula, ← ZMod.val_eq_zero]
  have hu := ZMod.val_lt u
  split <;> omega

theorem centeredResidue_neg_zmod_pos_iff {n : ℕ} [NeZero n] (u : ZMod n) :
    0 < centeredResidue (n : ℤ) ((-u).val : ℤ) ↔ n / 2 + 1 ≤ u.val := by
  rw [centeredResidue_neg_zmod_formula]
  have hu := ZMod.val_lt u
  split <;> omega

theorem centeredResidue_neg_zmod_neg_iff {n : ℕ} [NeZero n] (u : ZMod n) :
    centeredResidue (n : ℤ) ((-u).val : ℤ) < 0 ↔ 1 ≤ u.val ∧ u.val ≤ n / 2 := by
  rw [centeredResidue_neg_zmod_formula]
  have hu := ZMod.val_lt u
  split <;> omega

end Paper
