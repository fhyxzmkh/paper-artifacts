import Paper.Table1PackedRows
import Mathlib.Data.Fin.Rev

set_option autoImplicit false

namespace Paper

/-- Reversing the bounded rectangle before the final shift gives exactly the
original packed row, with the origin handled separately. -/
theorem packedBlockRowFast_eq_packedBlockRow {P Q a b : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hSpan : Q*a+P*b < P*Q)
    (w : ℕ) (c : ℕ → ℕ → ℕ) (negate : Bool) :
    packedBlockRowFast P Q w a b c negate = packedBlockRow P Q w a b c negate := by
  cases negate
  · rfl
  let F (x : Fin (a+1)) (y : Fin (b+1)) : ℕ :=
    (if x.val=a ∧ y.val=b then 0 else c (a-x.val) (b-y.val)) *
      ((2 : ℕ)^w)^(packedBlockIndex P Q false x.val y.val+(P*Q-(Q*a+P*b)))
  let D (x : Fin (a+1)) (y : Fin (b+1)) : ℕ :=
    if y=0 then if x=0 then c 0 0 else 0 else 0
  have hBound (x : Fin (a+1)) (y : Fin (b+1)) : Q*x.val+P*y.val < P*Q :=
    (Nat.add_le_add (Nat.mul_le_mul_left Q (Nat.lt_succ_iff.mp x.isLt))
      (Nat.mul_le_mul_left P (Nat.lt_succ_iff.mp y.isLt))).trans_lt hSpan
  have hReverse {k : ℕ} (x : Fin (k+1)) : x.rev.val+x.val = k := by
    simp only [Fin.val_rev]
    have hx := x.isLt
    omega
  have hTerm (x : Fin (a+1)) (y : Fin (b+1)) :
      F x.rev y.rev+D x y = c x.val y.val*((2 : ℕ)^w)^(packedBlockIndex P Q true x.val y.val) := by
    change
      (if x.rev.val=a ∧ y.rev.val=b then 0 else c (a-x.rev.val) (b-y.rev.val)) *
          ((2 : ℕ)^w)^(((Q*x.rev.val+P*y.rev.val)%(P*Q))+(P*Q-(Q*a+P*b)))+
        (if y=0 then if x=0 then c 0 0 else 0 else 0) =
      c x.val y.val*((2 : ℕ)^w)^((P*Q-(Q*x.val+P*y.val)%(P*Q))%(P*Q))
    rw [Nat.mod_eq_of_lt (hBound x.rev y.rev),Nat.mod_eq_of_lt (hBound x y)]
    have hx := hReverse x
    have hy := hReverse y
    by_cases hOrigin : x=0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := hOrigin
      simp
    have hAway : ¬ (x.rev.val=a ∧ y.rev.val=b) := by
      rintro ⟨hxa,hyb⟩
      apply hOrigin
      exact ⟨Fin.ext (by simp only [Fin.val_zero]; omega),
        Fin.ext (by simp only [Fin.val_zero]; omega)⟩
    have hPos : 0 < Q*x.val+P*y.val := by
      by_cases h : x=0
      · have hv : 0 < y.val := by
          apply Nat.pos_of_ne_zero
          intro he
          exact hOrigin ⟨h,Fin.ext (by simpa using he)⟩
        have hp := Nat.mul_pos hP hv
        omega
      · have hv : 0 < x.val := by
          apply Nat.pos_of_ne_zero
          intro he
          exact h (Fin.ext (by simpa using he))
        have hp := Nat.mul_pos hQ hv
        omega
    have hBalance : (Q*x.rev.val+P*y.rev.val)+(Q*x.val+P*y.val) = Q*a+P*b := by
      calc
        _ = Q*(x.rev.val+x.val)+P*(y.rev.val+y.val) := by ring
        _ = _ := by rw [hx,hy]
    have hShift : Q*x.rev.val+P*y.rev.val+(P*Q-(Q*a+P*b)) = P*Q-(Q*x.val+P*y.val) := by
      omega
    rw [ite_eq_right hAway,show a-x.rev.val=x.val by omega,show b-y.rev.val=y.val by omega,
      hShift,Nat.mod_eq_of_lt (show P*Q-(Q*x.val+P*y.val)<P*Q by omega)]
    by_cases hy₀ : y=0
    · have hx₀ : x ≠ 0 := fun h => hOrigin ⟨h,hy₀⟩
      simp [hx₀,hy₀]
    · simp [hy₀]
  have hReindex :
      (∑ x : Fin (a+1), ∑ y : Fin (b+1), F x y) =
        ∑ x : Fin (a+1), ∑ y : Fin (b+1), F x.rev y.rev := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun x => ?_
    simp only [Fin.revPerm_apply,Fin.rev_rev]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun y => ?_
    simp only [Fin.revPerm_apply,Fin.rev_rev]
  have hCenter : (∑ x : Fin (a+1), ∑ y : Fin (b+1), D x y) = c 0 0 := by
    simp [D]
  change
    (packedBlockRow P Q w a b
      (fun x y => if x=a ∧ y=b then 0 else c (a-x) (b-y)) false
        <<< (w*(P*Q-(Q*a+P*b))))+c 0 0 = _
  rw [Nat.shiftLeft_eq,pow_mul,packedBlockRow_eq_sum,packedBlockRow_eq_sum]
  simp only [Finset.sum_mul,Nat.mul_assoc,← pow_add]
  change (∑ x : Fin (a+1), ∑ y : Fin (b+1), F x y)+c 0 0 = _
  rw [hReindex,← hCenter]
  simp_rw [← Finset.sum_add_distrib,hTerm]

end Paper
