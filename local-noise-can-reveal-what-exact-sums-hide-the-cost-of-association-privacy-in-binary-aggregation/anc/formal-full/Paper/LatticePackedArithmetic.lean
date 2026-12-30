import Paper.LatticePackedRounding

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {N : ℕ} [NeZero N]

theorem packedRoundedMultiply_eq {p l : ℕ} (hl : 0 < l)
    (a b : ZMod N → ℕ) (hMass : (∑ i, a i)*(∑ i, b i) < 2^(p+l)-1)
    (hMask : N*(2^l-1) < 2^(p+l)-1) :
    packedRoundedMultiply N p l (packCyclicDigits (2^(p+l)) a) (packCyclicDigits (2^(p+l)) b) =
      packCyclicDigits (2^(p+l)) (roundedCyclicConvolution (2^p) a b) := by
  have hw : 1 < (2 : ℕ)^(p+l) := one_lt_pow₀ (by decide) (by omega)
  simp only [packedRoundedMultiply]
  rw [packCyclicDigits_convolution_mod _ hw a b hMass]
  exact packedDigit_round hl _ ((sum_cyclicConvolution a b).trans_lt hMass) hMask

theorem packedDigit_dot (B : ℕ) (hB : 1 < B) (a b : ZMod N → ℕ)
    (hMass : (∑ i, a i)*(∑ i, b i) < B-1) :
    ((packCyclicDigits B a * packCyclicDigits B b) % (B^N-1)) % B =
      ∑ i, a i * b (-i) := by
  rw [packCyclicDigits_convolution_mod B hB a b hMass]
  have h := packCyclicDigits_div_mod B hB (cyclicConvolution a b)
    ((sum_cyclicConvolution a b).trans_lt (hMass.trans_le (Nat.sub_le _ _))) 0
  simpa only [ZMod.val_zero, pow_zero, Nat.div_one, cyclicConvolution, zero_sub] using h

theorem packCyclicDigits_mass_mod (B : ℕ) (hB : 1 < B) (a : ZMod N → ℕ)
    (hMass : ∑ i, a i < B-1) :
    packCyclicDigits B a % (B-1) = ∑ i, a i := by
  let _ : NeZero (B-1) := ⟨(Nat.sub_pos_of_lt hB).ne'⟩
  have h : (B : ZMod (B-1)) = 1 := by
    have he : B = (B-1)+1 := by omega
    calc
      (B : ZMod (B-1)) = (((B-1)+1 : ℕ) : ZMod (B-1)) := congrArg (fun x : ℕ => (x : ZMod (B-1))) he
      _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  have hh : (↑(packCyclicDigits B a) : ZMod (B-1)) = ↑(∑ i, a i) := by
    simp only [packCyclicDigits, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, h, one_pow, mul_one]
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hMass] using congrArg ZMod.val hh

end Paper

