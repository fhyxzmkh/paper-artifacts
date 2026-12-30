import Paper.LatticeFourierBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

namespace Paper

noncomputable def signGaussianExponent (m x : ℝ) : ℂ := ⟨-x^2/2,m*x⟩

theorem signGaussianExponent_norm_sq (m x : ℝ) :
    ‖signGaussianExponent m x‖^2 = x^4/4 + m^2*x^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (-x^2/2)*(-x^2/2) + (m*x)*(m*x) = _
  ring

theorem biasedSignCharacteristic_taylor (m x : ℝ) (hm : |m| ≤ 1/2) (hx : |x| ≤ 1/2) :
    ‖biasedSignCharacteristic m x - Complex.exp (signGaussianExponent m x)‖ ≤
      |x|^4 + |x|^3 + m^2*x^2 := by
  let z := signGaussianExponent m x
  have hn : ‖z‖ ≤ 1 := by
    have ha : x^2 ≤ 1/4 := by
      have h := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr hx
      norm_num [sq_abs] at h
      exact h
    have hm' : m^2 ≤ 1/4 := by
      have h := (sq_le_sq₀ (abs_nonneg m) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr hm
      norm_num [sq_abs] at h
      exact h
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [signGaussianExponent_norm_sq]
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x),
      mul_le_mul_of_nonneg_right hm' (sq_nonneg x), ha]
  have hcos :
      |Real.cos x - (1 - x^2/2)| ≤ |x|^4 / 24 := by
    have h₁ := Real.one_sub_sq_div_two_le_cos (x := x)
    have hab : |x|^4 = x^4 := by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), hab]
    linarith only [Real.cos_le_one_sub_sq_div_two_add_pow_four x]
  have hsin : |m * Real.sin x - m*x| ≤ |x|^3/12 := by
    rw [← mul_sub, abs_mul]
    have hh : |Real.sin x - x| ≤ |x|^3/6 := by simpa only [abs_sub_comm] using Real.abs_sub_sin_le x
    have h := mul_le_mul hm hh (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)
    linarith only [h]
  have hf : ‖biasedSignCharacteristic m x - (1+z)‖ ≤ |x|^4/24 + |x|^3/12 := by
    have h := Complex.norm_le_abs_re_add_abs_im (biasedSignCharacteristic m x - (1+z))
    refine h.trans (add_le_add ?_ ?_)
    · simpa [biasedSignCharacteristic,z,signGaussianExponent, neg_div, sub_eq_add_neg] using hcos
    · simpa [biasedSignCharacteristic,z,signGaussianExponent] using hsin
  have he : ‖(1+z) - Complex.exp z‖ ≤ ‖z‖^2 := by
    rw [norm_sub_rev, sub_add_eq_sub_sub]
    exact Complex.norm_exp_sub_one_sub_id_le hn
  have htri : ‖biasedSignCharacteristic m x - Complex.exp z‖ ≤
      ‖biasedSignCharacteristic m x - (1+z)‖ + ‖(1+z) - Complex.exp z‖ := by
    rw [show biasedSignCharacteristic m x - Complex.exp z =
        biasedSignCharacteristic m x - (1+z) + ((1+z) - Complex.exp z) by ring]
    exact norm_add_le _ _
  refine (htri.trans (add_le_add hf he)).trans ?_
  rw [signGaussianExponent_norm_sq, show x^4 = |x|^4 by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]]
  linarith only [pow_nonneg (abs_nonneg x) 4, pow_nonneg (abs_nonneg x) 3]

end Paper
