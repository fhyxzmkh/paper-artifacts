import V8Math.GainShiftLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gain_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x^(n+2)/((n+2).factorial:ℝ)) (Real.exp x-1-x) := by
  have h := (hasSum_nat_add_iff' 2).mpr (exp_series_sum x)
  simpa [Finset.sum_range_succ,sub_add_eq_sub_sub] using h

theorem gain_exp_bound {d t : ℝ} (hd : 0 ≤ d) (ht : |t| ≤ 1) :
    Real.exp (d*t^2)-1-d*t^2 ≤ t^4*(Real.exp d-1-d) := by
  apply hasSum_le _ (gain_exp_series _) ((gain_exp_series _).mul_left _)
  intro i
  have h1 : t^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have h2 : (t^2)^i ≤ 1 := pow_le_one₀ (sq_nonneg t) h1
  rw [mul_pow,pow_add (t^2),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ d^(i+2)*t^4 by positivity)]

theorem gain_exp_single {t : ℝ} (ht : |t| ≤ 1) :
    √(Real.exp (1*t^2)-1-1*t^2) ≤ t^2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨sq_nonneg _,(gain_exp_bound zero_le_one ht).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (show Real.exp 1-1-1 ≤ 1 by
    linarith [Real.exp_one_lt_d9]) (show 0 ≤ t^4 by positivity)]

theorem gain_exp_group {t : ℝ} (ht : |t| ≤ 1) :
    √(Real.exp (3*t^2)-1-3*t^2) ≤ 5*t^2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(gain_exp_bound (by norm_num : (0:ℝ) ≤ 3) ht).trans ?_⟩
  have he : Real.exp 3 ≤ 3^3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    norm_num
    linarith [Real.exp_one_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left (show Real.exp 3-1-3 ≤ 25 by linarith)
    (show 0 ≤ t^4 by positivity)]

end
end V8.RealModel
