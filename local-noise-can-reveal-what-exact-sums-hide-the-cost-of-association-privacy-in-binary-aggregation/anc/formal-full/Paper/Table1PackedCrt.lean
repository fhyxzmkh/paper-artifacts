import Paper.Table1PackedRows
import Mathlib.Algebra.Group.Prod

set_option autoImplicit false

namespace Paper

open scoped BigOperators

private theorem adjacentCoprime (P : ℕ) : P.Coprime (P+1) := by
  rw [Nat.add_comm P 1, Nat.coprime_add_self_right]
  simp

def adjacentBlockEquiv (P : ℕ) : ZMod (P*(P+1)) ≃+ ZMod P × ZMod (P+1) :=
  (ZMod.chineseRemainder (adjacentCoprime P)).toAddEquiv.trans
    ((AddEquiv.refl (ZMod P)).prodCongr (AddEquiv.neg (ZMod (P+1))))

theorem adjacentBlockEquiv_encode (P x y : ℕ) :
    adjacentBlockEquiv P ((P+1)*x+P*y : ZMod (P*(P+1))) =
      ((x : ZMod P), (y : ZMod (P+1))) := by
  have h₁ : (P : ZMod P) = 0 := ZMod.natCast_self P
  have h₂ : (P : ZMod (P+1))+1 = 0 := by
    rw [← Nat.cast_succ, ZMod.natCast_self]
  have h₃ : (P : ZMod (P+1)) = -1 := eq_neg_of_add_eq_zero_left h₂
  unfold adjacentBlockEquiv
  rw [AddEquiv.trans_apply, Prod.ext_iff]
  change ((ZMod.chineseRemainder (adjacentCoprime P))
      (((P : ZMod (P*(P+1)))+1)*x+P*y)).1 =
      (x : ZMod P) ∧ -((ZMod.chineseRemainder (adjacentCoprime P))
      (((P : ZMod (P*(P+1)))+1)*x+P*y)).2 = (y : ZMod (P+1))
  simp only [map_add, map_mul, map_one, map_natCast, Prod.fst_add, Prod.snd_add, Prod.fst_mul,
    Prod.snd_mul, Prod.fst_one, Prod.snd_one, Prod.fst_natCast, Prod.snd_natCast, h₁, h₃]
  constructor <;> ring

theorem packedBlockIndex_adjacent (P : ℕ) [NeZero P] (negate : Bool) (x y : ℕ) :
    packedBlockIndex P (P+1) negate x y =
      (if negate then -((P+1)*x+P*y : ZMod (P*(P+1)))
        else ((P+1)*x+P*y : ZMod (P*(P+1)))).val := by
  let _ : NeZero (P*(P+1)) := ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩
  have hv : ((P+1)*x+P*y : ZMod (P*(P+1))).val = ((P+1)*x+P*y)%(P*(P+1)) := by
    norm_cast
    exact ZMod.val_natCast _ _
  cases negate
  · simpa [packedBlockIndex] using hv.symm
  · let z : ZMod (P*(P+1)) := (P+1)*x+P*y
    change (P*(P+1)-((P+1)*x+P*y)%(P*(P+1)))%(P*(P+1)) = (-z).val
    rw [← hv]
    have h := ZMod.val_lt z
    rw [← ZMod.val_natCast]
    congr 1
    rw [Nat.cast_sub h.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

end Paper

