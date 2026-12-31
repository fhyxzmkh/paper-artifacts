import V8Math.AbsoluteSlope
import V8Math.PairSigns

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pairP (x : ℝ) := 2*oddGaussianTail x
def pairSlope (x : ℝ) := 2*tailSlope x
def pairC := 2*halfUnit
def pairStar : ℝ := 8/(π*√3)
def pairM₀ := 8*halfUnit/π*Real.arctan halfNoise
def pairM₁ : ℝ := 2/π
def pairM₂ := 4*capBiasUnit^3/3

theorem pairM₀_eq : pairM₀ = 8*Real.arctan (1/√2)/(π*√π) := by
  rw [pairM₀,halfUnit_eq,halfNoise,Real.sqrt_div zero_le_one,Real.sqrt_one]
  ring

theorem pairM₂_eq : pairM₂ = 32/(3*(√(2*π))^3) := by
  have h := capBiasUnit_density
  simp [phi_eq] at h
  rw [pairM₂,← h,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem pairM₀_integral :
    (∫ x, |pairP x| * pairSlope x ∂standardG) = pairM₀ := by
  have he (x : ℝ) : |pairP x| * pairSlope x = 4*(tailSlope x*|oddGaussianTail x|) := by
    rw [pairP,pairSlope,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have ha (x : ℝ) : |oddGaussianTail (halfNoise*x)| = oddGaussianTail (halfNoise*|x|) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx,abs_of_nonneg (oddGaussianTail_nonneg (mul_nonneg halfNoise_pos.le hx))]
    · rw [abs_of_nonpos hx,mul_neg,oddGaussianTail_odd]
      exact abs_of_nonpos (by
        have hv := oddGaussianTail_nonneg (mul_nonneg halfNoise_pos.le (neg_nonneg.mpr hx))
        rw [mul_neg,oddGaussianTail_odd] at hv
        linarith)
  simp_rw [he]
  rw [integral_const_mul,slope_half_integral (fun x => |oddGaussianTail x|)]
  simp_rw [ha]
  rw [absolute_sign_mean,pairM₀]
  ring

theorem pairM₁_integral :
    (∫ x, |x| * pairSlope x ∂standardG) = pairM₁ := by
  have h := absolute_slope 1
  have he (x : ℝ) : |x| * pairSlope x = 2*(|x| * tailSlope (1*|x|)) := by
    rw [pairSlope,tailSlope_eq,tailSlope_eq,one_mul,sq_abs]
    ring
  simp_rw [he]
  rw [integral_const_mul,h,pairM₁]
  ring

theorem pairM₂_integral :
    (∫ x, |x| * pairSlope x^2 ∂standardG) = pairM₂ := by
  have he (x : ℝ) : |x| * pairSlope x^2 =
      (4*capBiasUnit^2)*(|x| * Real.exp ((1-3)*x^2/2)) := by
    rw [pairSlope,tailSlope_eq,mul_pow,mul_pow,sq (Real.exp _),← Real.exp_add,
      show -x^2/2+ -x^2/2 = (1-3)*x^2/2 by ring]
    ring
  simp_rw [he]
  rw [integral_const_mul,absolute_dilation (by norm_num),pairM₂]
  ring

theorem pairP_first : (∫ x, x*pairP x ∂standardG) = pairC := by
  simp_rw [pairP,mul_left_comm _ (2:ℝ)]
  rw [integral_const_mul,oddGaussianTail_first,pairC,halfUnit,mul_comm halfNoise]

theorem pairP_second : (∫ x, pairP x^2 ∂standardG) = 4/3 := by
  simp_rw [pairP,mul_pow]
  rw [integral_const_mul,oddGaussianTail_moment]
  norm_num

theorem pairSlope_mean : (∫ x, pairSlope x ∂standardG) = pairC := by
  unfold pairSlope
  rw [integral_const_mul,tailSlope_mean,pairC]

theorem pairSlope_second : (∫ x, pairSlope x^2 ∂standardG) = pairStar := by
  simp_rw [pairSlope,mul_pow]
  rw [integral_const_mul,tailSlope_second,pairStar]
  ring

end
end V8.RealModel
