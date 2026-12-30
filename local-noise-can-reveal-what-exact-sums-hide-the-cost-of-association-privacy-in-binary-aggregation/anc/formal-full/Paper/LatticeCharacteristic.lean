import Paper.LatticeFourierBound

set_option autoImplicit false

namespace Paper

noncomputable def signedBitWeight (m : ℝ) (y : Bool) : ℝ := (1 + m * sign y) / 2

theorem signedBitWeight_characteristic (m s : ℝ) :
    ∑ y : Bool, (signedBitWeight m y : ℂ) * Complex.exp ((s * sign y : ℝ) * Complex.I) =
      biasedSignCharacteristic m s := by
  rw [Fintype.sum_bool]
  have he (u : ℝ) : Complex.exp ((u : ℂ) * Complex.I) =
      (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hf : Complex.exp ((s * sign false : ℝ) * Complex.I) =
      (Real.cos s : ℂ) - (Real.sin s : ℂ) * Complex.I := by
    simpa only [sign, Bool.false_eq_true, ite_false, mul_neg, mul_one, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using he (-s)
  have ht : Complex.exp ((s * sign true : ℝ) * Complex.I) =
      (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I := by
    simpa only [sign, ite_true, mul_one] using he s
  rw [hf, ht]
  apply Complex.ext <;> simp [biasedSignCharacteristic, signedBitWeight, sign]
  all_goals
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
    ring
theorem independentSign_characteristic (n : ℕ) (m : Fin n → ℝ) (s : ℝ) :
    ∑ y : Fin n → Bool, ((∏ i, signedBitWeight (m i) (y i)) : ℝ) *
      Complex.exp ((s * ∑ i, sign (y i) : ℝ) * Complex.I) =
      ∏ i, biasedSignCharacteristic (m i) s := by
  have h (y : Fin n → Bool) :
      ((s * ∑ i, sign (y i) : ℝ) : ℂ) * Complex.I =
        ∑ i, ((s * sign (y i) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  simp only [h, Complex.ofReal_prod, Complex.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => (signedBitWeight (m i) y : ℂ) *
    Complex.exp ((s * sign y : ℝ) * Complex.I))]
  simp only [signedBitWeight_characteristic]

end Paper
