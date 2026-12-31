import V8Math.DecayField

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {K : ℝ} {f : ℝ → ℝ}

theorem DecayBound.pow_int (h : DecayBound K f) (mf : Measurable f) (n : ℕ) :
    Integrable (fun x => x^n*f x) := by
  have hf := falling_exp_int.comp_div (show (2:ℝ) ≠ 0 by norm_num)
  apply (hf.const_mul ((2:ℝ)^n*n.factorial*K)).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp _ (div_nonneg (abs_nonneg x) (by norm_num : (0:ℝ) ≤ 2)) n)
  rw [div_pow,div_le_iff₀ (by positivity)] at hh
  apply (mul_le_mul hh (h x) (abs_nonneg _) (by positivity)).trans_eq
  calc
    _ = 2^n*(n.factorial:ℝ)*K*(exp (|x|/2)*exp (-|x|)) := by ring
    _ = _ := by rw [← exp_add,show |x|/2 + -|x| = -(|x|/2) by ring]

theorem DecayBound.x_int (h : DecayBound K f) (mf : Measurable f) :
    Integrable (fun x => x*f x) := by simpa using h.pow_int mf 1

theorem DecayBound.upper (h : DecayBound K f) (mf : Measurable f) (x : ℝ) :
    |∫ y in Ioi x, f y| ≤ K * exp (-x) := by
  apply (abs_integral_le_integral_abs).trans
  have hi := (integrableOn_exp_neg_Ioi x).const_mul K
  apply (setIntegral_mono_on (h.int mf).abs.integrableOn hi measurableSet_Ioi
    (fun y _ => (h y).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (le_abs_self y))) h.nonneg))).trans
  rw [integral_const_mul,integral_exp_neg_Ioi]

end
end V8.RealModel
