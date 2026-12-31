import V8Math.SignDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {a b : ℝ}

theorem smoothSign_cov (v : ℝ) (hb : |b| = 1) (ha : |a| < 0.8) :
    (∫ x, signProduct v b a x ∂standardG) = oddGaussianTail v ^ 2 +
      b * (2/π) * ∫ t in (0:ℝ)..a^2, corrDensity v b t := by
  have ht (t : ℝ) (h : t ∈ uIcc 0 a) : |t| < 0.8 := by
    have h1 := abs_lt.mp ha
    exact abs_lt.mpr ⟨lt_of_lt_of_le (lt_min (by norm_num) h1.1) h.1,
      lt_of_le_of_lt h.2 (max_lt (by norm_num) h1.2)⟩
  have hsq : (fun t : ℝ => t^2) '' (uIcc 0 a) ⊆ Icc 0 0.8 := by
    rintro _ ⟨t,h,rfl⟩
    exact ⟨sq_nonneg _,by nlinarith [sq_abs t,abs_nonneg t,ht t h]⟩
  have hg := (corrDensity_cont v hb).mono hsq
  have hd (t : ℝ) (_ : t ∈ uIcc 0 a) : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 2
  have hc : ContinuousOn (fun t : ℝ => 2*t) (uIcc 0 a) := by fun_prop
  have he := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  have hm : ContinuousOn (corrDensity v b ∘ (fun t => t^2)) (uIcc 0 a) :=
    hg.comp (by fun_prop) (mapsTo_image _ _)
  have hder (t : ℝ) (h : t ∈ uIcc 0 a) :
      HasDerivAt (fun r => ∫ x, signProduct v b r x ∂standardG)
        (b*(2/π)*((corrDensity v b ∘ (fun r => r^2)) t * (2*t))) t := by
    have h0 := signProduct_expect_deriv v hb (ht t h)
    rw [signKernel_expect v hb (ht t h).le] at h0
    convert h0 using 1
    simp only [Function.comp_apply]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => ∫ x, signProduct v b r x ∂standardG)
    (f' := fun t => b*(2/π)*((corrDensity v b ∘ (fun r => r^2)) t * (2*t))) hder
    ((continuousOn_const.mul (hm.mul hc)).intervalIntegrable)
  have hz (x : ℝ) : signProduct v b 0 x = oddGaussianTail v ^ 2 := by
    simp [signProduct,smoothSign_zero,sq]
  rw [intervalIntegral.integral_const_mul,he] at hi
  simp only [hz,integral_const,probReal_univ,one_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at hi
  linarith

theorem smoothSign_square (v : ℝ) (ha : |a| < 0.8) :
    (∫ x, smoothSign v a x ^ 2 ∂standardG) = oddGaussianTail v ^ 2 +
      (2/π) * ∫ t in (0:ℝ)..a^2, corrDensity v 1 t := by
  simpa only [signProduct,one_mul,sq] using smoothSign_cov v (b := 1) abs_one ha

end
end V8.RealModel
