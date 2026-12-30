import Paper.LatticePackedBounds

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {N : ℕ} [NeZero N]

theorem packedPowerLoop_lower {p l : ℕ} (hl : 0 < l) {f : ZMod N → ℝ}
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : N*(2^l-1) < 2^(p+l)-1)
    (hf : ∑ i, f i = 1) (count pair current s t : ℕ)
    (hPair : PackedLowerMass (2^p) (2^(p+l)) pair (cyclicConvolutionPower f s))
    (hCur : PackedLowerMass (2^p) (2^(p+l)) current (cyclicConvolutionPower f t)) :
    PackedLowerMass (2^p) (2^(p+l)) (packedPowerLoop N p l pair current count)
      (cyclicConvolutionPower f (t+count*s)) := by
  induction count using Nat.strong_induction_on generalizing pair current s t with
  | ind count ih =>
    rw [packedPowerLoop]
    by_cases h : count = 0
    · rw [dite_eq_left h, h, zero_mul, add_zero]
      exact hCur
    · rw [dite_eq_right h]
      have hHalf : count/2 < count := by omega
      have hp := cyclicConvolutionPower_mass f hf s
      have ht := cyclicConvolutionPower_mass f hf t
      have hS : PackedLowerMass (2^p) (2^(p+l)) (packedRoundedMultiply N p l pair pair)
          (cyclicConvolutionPower f (s+s)) := by
        rw [cyclicConvolutionPower_add]
        exact PackedLowerMass.primitive hl hMass hMask hp hp hPair hPair
      split_ifs with hb
      · have he : t+(count/2)*(s+s) = t+count*s := by
          have hB : count = count/2*2 := by omega
          calc
            _ = t+(count/2*2)*s := by ring
            _ = _ := by rw [← hB]
        simpa only [he] using ih (count/2) hHalf _ _ (s+s) t hS hCur
      · have hc : PackedLowerMass (2^p) (2^(p+l)) (packedRoundedMultiply N p l current pair)
          (cyclicConvolutionPower f (t+s)) := by
          rw [cyclicConvolutionPower_add]
          exact PackedLowerMass.primitive hl hMass hMask ht hp hCur hPair
        have he : (t+s)+(count/2)*(s+s) = t+count*s := by
          have hB : count = count/2*2+1 := by omega
          calc
            _ = t+(count/2*2+1)*s := by ring
            _ = _ := by rw [← hB]
        simpa only [he] using ih (count/2) hHalf _ _ (s+s) (t+s) hS hc

end Paper

