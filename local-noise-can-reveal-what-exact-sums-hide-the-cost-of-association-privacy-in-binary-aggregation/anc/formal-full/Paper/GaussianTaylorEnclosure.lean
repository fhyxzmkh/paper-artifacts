import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 1600

namespace Paper

open Set
open scoped BigOperators Interval

noncomputable def gaussianExpSeries (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 64, x^j/(j.factorial : ℝ)

noncomputable def gaussianExpError : ℝ :=
  (8 : ℝ)^64/(Nat.factorial 64 : ℝ)*2

noncomputable def gaussianIntegratedExpSeries (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 64,
    (-(1/2 : ℝ))^j*(x^(2*j+1)/((2*j : ℕ)+1 : ℝ))/(j.factorial : ℝ)

noncomputable def gaussianExponentialIntegral (x : ℝ) : ℝ :=
  ∫ t in 0..x, Real.exp (-(1/2 : ℝ)*t^2)

theorem abs_exp_sub_gaussianExpSeries {x : ℝ} (hx : |x| ≤ 8) :
    |Real.exp x-gaussianExpSeries x| ≤ gaussianExpError := by
  have hx' : ‖(x : ℂ)‖ / ((64 : ℕ).succ : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real]
    norm_num
    linarith only [hx]
  have h := Complex.exp_bound' (n := 64) hx'
  have he : (gaussianExpSeries x : ℂ) =
      ∑ j ∈ Finset.range 64, (x : ℂ)^j/(j.factorial : ℂ) := by
    simp [gaussianExpSeries]
  rw [← he,← Complex.ofReal_exp,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real] at h
  exact h.trans (by
    unfold gaussianExpError
    gcongr
    simpa only [Real.norm_eq_abs] using hx)

private theorem integral_gaussianExpSeries (r : ℝ) :
    ∫ t in 0..r, gaussianExpSeries (-(1/2 : ℝ)*t^2) = gaussianIntegratedExpSeries r := by
  unfold gaussianExpSeries gaussianIntegratedExpSeries
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow,← pow_mul]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,
      zero_pow (by omega : 2*j+1 ≠ 0),sub_zero]
  · intro j _
    exact (show Continuous fun t : ℝ => (-(1/2 : ℝ)*t^2)^j/(j.factorial : ℝ) by
      fun_prop).intervalIntegrable _ _

theorem abs_gaussianExponentialIntegral_sub_series {x : ℝ} (hx : |x| ≤ 4) :
    |gaussianExponentialIntegral x-gaussianIntegratedExpSeries x| ≤ gaussianExpError*|x| := by
  have hExp : Continuous fun t : ℝ => Real.exp (-(1/2 : ℝ)*t^2) := by fun_prop
  have hPol : Continuous fun t : ℝ => gaussianExpSeries (-(1/2 : ℝ)*t^2) := by
    unfold gaussianExpSeries
    fun_prop
  rw [gaussianExponentialIntegral,← integral_gaussianExpSeries,
    ← intervalIntegral.integral_sub (hExp.intervalIntegrable 0 x) (hPol.intervalIntegrable 0 x),
    ← Real.norm_eq_abs]
  suffices h : ‖∫ t in 0..x, Real.exp (-(1/2 : ℝ)*t^2)-gaussianExpSeries (-(1/2 : ℝ)*t^2)‖
      ≤ gaussianExpError*|x-0| by simpa only [sub_zero] using h
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro t ht
  have hx' := abs_le.mp hx
  have ht' : |t| ≤ 4 := abs_le.mpr
    ⟨(le_min (by norm_num) hx'.1).trans ht.1.le,ht.2.trans (max_le (by norm_num) hx'.2)⟩
  have ht'' : |(-(1/2 : ℝ))*t^2| ≤ 8 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    have hs := pow_le_pow_left₀ (abs_nonneg t) ht' 2
    rw [sq_abs] at hs
    norm_num at hs ⊢
    linarith only [hs]
  rw [Real.norm_eq_abs]
  exact abs_exp_sub_gaussianExpSeries ht''

end Paper

