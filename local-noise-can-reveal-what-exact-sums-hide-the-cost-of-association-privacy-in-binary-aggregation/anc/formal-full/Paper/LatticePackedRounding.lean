import Paper.LatticeRoundedConvolution
import Paper.LatticePackedKernel

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {N : ℕ} [NeZero N]

theorem packCyclicDigits_testBit {w j : ℕ} (hw : 0 < w) (hj : j < w)
    (a : ZMod N → ℕ) (ha : ∑ i, a i < 2^w) (i : ZMod N) :
    (packCyclicDigits (2^w) a).testBit (j+w*i.val) = (a i).testBit j := by
  have h := congrArg (fun n : ℕ => n.testBit j)
    (packCyclicDigits_div_mod (2^w) (one_lt_pow₀ (by decide) hw.ne') a ha i)
  simpa only [← pow_mul, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow] using h

theorem packCyclicDigits_testBit_high {w j : ℕ} (hw : 0 < w) (hj : w*N ≤ j)
    (a : ZMod N → ℕ) (ha : ∑ i, a i < 2^w-1) :
    (packCyclicDigits (2^w) a).testBit j = false := by
  apply Nat.testBit_lt_two_pow
  have h := packCyclicDigits_lt (2^w) (one_lt_pow₀ (by decide) hw.ne') a ha
  rw [← pow_mul] at h
  exact (h.trans_le (Nat.sub_le _ _)).trans_le (pow_le_pow_right₀ (by decide) hj)

theorem packedDigitMask_eq {p w : ℕ} (hw : 0 < w) :
    packedDigitMask N p w = packCyclicDigits (2^w) (fun _ : ZMod N => 2^p-1) := by
  have hb : 0 < (2 : ℕ)^w-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hw.ne')
  have he (n : ℕ) :
      (∑ i ∈ Finset.range n, ((2 : ℕ)^w)^i) * (2^w-1) = (2^w)^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mul, ih, pow_succ, Nat.mul_sub_left_distrib, mul_one]
      have h : 1 ≤ ((2 : ℕ)^w)^n := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h' : ((2 : ℕ)^w)^n ≤ (2^w)^n*2^w := Nat.le_mul_of_pos_right _ (by positivity)
      omega
  rw [packedDigitMask, ← he, Nat.mul_div_cancel _ hb, packCyclicDigits, Finset.sum_mul]
  rw [← (Fin.sum_univ_eq_sum_range fun i => ((2 : ℕ)^w)^i * (2^p-1))]
  let e : Fin N ≃ ZMod N :=
    { toFun := fun i => (i.val : ZMod N)
      invFun := fun i => ⟨i.val, ZMod.val_lt i⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [show (e i).val = i.val from ZMod.val_natCast_of_lt i.isLt]
  exact Nat.mul_comm _ _

theorem packedDigit_round {p l : ℕ} (hl : 0 < l)
    (a : ZMod N → ℕ) (ha : ∑ i, a i < 2^(p+l)-1)
    (hMask : N*(2^l-1) < 2^(p+l)-1) :
    (packCyclicDigits (2^(p+l)) a / 2^p) &&& packedDigitMask N l (p+l) =
      packCyclicDigits (2^(p+l)) (fun i => a i / 2^p) := by
  have hw : 0 < p+l := by omega
  have hm : ∑ _ : ZMod N, (2^l-1 : ℕ) < 2^(p+l)-1 := by
    simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id] using hMask
  have hd : ∑ i, a i / 2^p < 2^(p+l)-1 :=
    (Finset.sum_le_sum fun i _ => Nat.div_le_self _ _).trans_lt ha
  rw [packedDigitMask_eq hw]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_div_two_pow]
  let i := t/(p+l)
  let j := t%(p+l)
  have hj : j < p+l := Nat.mod_lt _ hw
  have ht : t = j+(p+l)*i := (Nat.mod_add_div _ _).symm
  by_cases hi : i < N
  · let k : ZMod N := (i : ZMod N)
    have hk : k.val = i := ZMod.val_natCast_of_lt hi
    rw [← hk] at ht
    rw [ht, packCyclicDigits_testBit hw hj _ (hm.trans_le (Nat.sub_le _ _)),
      packCyclicDigits_testBit hw hj _ (hd.trans_le (Nat.sub_le _ _)),
      Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    by_cases hJL : j < l
    · rw [decide_eq_true hJL, Bool.and_true, show j+(p+l)*k.val+p = (j+p)+(p+l)*k.val by omega]
      exact packCyclicDigits_testBit hw (by omega) _ (ha.trans_le (Nat.sub_le _ _)) k
    · rw [decide_eq_false hJL, Bool.and_false]
      symm
      apply Nat.testBit_lt_two_pow
      have hk' : a k < 2^(p+l) := (Finset.single_le_sum (f := a) (by simp)
        (Finset.mem_univ k)).trans_lt (ha.trans_le (Nat.sub_le _ _))
      exact hk'.trans_le (pow_le_pow_right₀ (by decide) (by omega))
  · have hT : (p+l)*N ≤ t := by
      rw [ht]
      exact (Nat.mul_le_mul_left _ (Nat.le_of_not_gt hi)).trans (Nat.le_add_left _ _)
    rw [packCyclicDigits_testBit_high hw hT _ hm, Bool.and_false,
      packCyclicDigits_testBit_high hw hT _ hd]

end Paper

