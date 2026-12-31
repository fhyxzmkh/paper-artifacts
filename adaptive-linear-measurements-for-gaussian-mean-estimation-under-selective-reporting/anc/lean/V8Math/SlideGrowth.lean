import V8Math.EvenWeight

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem pairP_bound (x : ℝ) : |pairP x| ≤ 2 := by
  rw [pairP,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by norm_num) (oddGaussianTail_bound _)

theorem pairSlope_bound (x : ℝ) : |pairSlope x| ≤ 2 := by
  rw [pairSlope,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (tailSlope_nonneg _)]
  exact mul_le_of_le_one_right (by norm_num) ((tailSlope_bound _).trans biasUnit_bounds.2.2.2)

theorem pairDQ_bound (x : ℝ) : |pairDQ x| ≤ 2+|x| := by
  unfold pairDQ gaussD pairQ'
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (signStep_bound _)).trans
    (pairSlope_bound x)) (mul_le_of_le_one_right (abs_nonneg _) (pairQ_bound x))

theorem pairD2P_bound (x : ℝ) : |pairD2P x| ≤ (|x|^2+1)*2+3*|x| * 2 := by
  rw [pairD2P_eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul (3:ℝ),abs_of_pos (by norm_num : (0:ℝ)<3)]
  have hh : |x^2-1| ≤ |x|^2+1 := by
    have h := abs_sub (x^2) (1:ℝ)
    rwa [abs_one,abs_pow] at h
  exact add_le_add (mul_le_mul hh (pairP_bound _) (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (pairSlope_bound _) (by positivity))

theorem pairD3_bound (x : ℝ) : |pairD3 x| ≤ |x|^3+3*|x| := by
  rw [pairD3_eq]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]

theorem pairG_tail {a v x : ℝ} (ha : |a| ≤ 3) (hv : v ∈ Icc (0:ℝ) 1) (hx : 10 ≤ |x|) :
    |pairG a v x| ≤ 20*|x|^3 := by
  have hv' : |v| ≤ 1 := by rw [abs_of_nonneg hv.1];exact hv.2
  have h1 : |a^2*v| ≤ 9 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) hv').trans
      ((pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (by norm_num))
  have h2 : |a^3*v^2/2| ≤ 27/2 := by
    rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) hv')).trans
        ((pow_le_pow_left₀ (abs_nonneg _) ha 3).trans (by norm_num))) (by norm_num)
  have h3 : |a*pairDQ x| ≤ 3*(2+|x|) := by
    rw [abs_mul];exact mul_le_mul ha (pairDQ_bound _) (abs_nonneg _) (by norm_num)
  have h4 : |a^2*v*pairD2P x| ≤ 9*((|x|^2+1)*2+3*|x| * 2) := by
    rw [abs_mul];exact mul_le_mul h1 (pairD2P_bound _) (abs_nonneg _) (by norm_num)
  have h5 : |a^3*v^2/2*pairD3 x| ≤ 27/2*(|x|^3+3*|x|) := by
    rw [abs_mul];exact mul_le_mul h2 (pairD3_bound _) (abs_nonneg _) (by norm_num)
  unfold pairG
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4)) h5).trans
  nlinarith only [hx,mul_le_mul_of_nonneg_right hx (abs_nonneg x),
    mul_le_mul_of_nonneg_right hx (sq_nonneg |x|)]

theorem parityWeight_upper {y : ℝ} (hy : |y| ≤ 0.03) (x : ℝ) :
    parityWeight y x ≤ Real.exp (0.00045+0.03*|x|) := by
  have hh : |y*x| ≤ 0.03*|x| := by rw [abs_mul];exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have hu : Real.cosh (y*x) ≤ Real.exp (0.03*|x|) := by
    have h1 := Real.exp_le_exp.mpr ((le_abs_self _).trans hh)
    have h2 := Real.exp_le_exp.mpr ((neg_le_abs _).trans hh)
    rw [Real.cosh_eq]
    linarith only [h1,h2]
  rw [parityWeight,Real.exp_add]
  have h0 : y^2/2 ≤ 0.00045 := by
    nlinarith only [sq_abs y,pow_le_pow_left₀ (abs_nonneg _) hy 2]
  exact mul_le_mul (Real.exp_le_exp.mpr h0) hu (Real.cosh_pos _).le (Real.exp_pos _).le

end
end V8.RealModel
