import V8Math.RaisedTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gaussian_square_mix {f g : ℝ → ℝ} (hf : MemLp f 2 standardG) (hg : MemLp g 2 standardG)
    (a b : ℝ) :
    (∫ x, (a*f x + b*g x)^2 ∂standardG) =
      a^2*(∫ x, f x^2 ∂standardG) + b^2*(∫ x, g x^2 ∂standardG) +
      2*a*b*(∫ x, f x*g x ∂standardG) := by
  have hfg : Integrable (fun x => f x*g x) standardG := hf.integrable_mul hg
  have h1 := hf.integrable_sq.const_mul (a^2)
  have h2 := hg.integrable_sq.const_mul (b^2)
  have h12 : Integrable (fun x => a^2*f x^2 + b^2*g x^2) standardG := h1.add h2
  have he (x) : (a*f x+b*g x)^2 = a^2*f x^2+b^2*g x^2+2*a*b*(f x*g x) := by ring
  simp_rw [he]
  rw [integral_add h12 (hfg.const_mul _),integral_add h1 h2,integral_const_mul,integral_const_mul,
    integral_const_mul]

def halfQuadratic (x : ℝ) := (halfUnit^2/2)*quadHermite x + (-halfUnit)*raisedTail x

theorem halfQuadratic_lp : MemLp halfQuadratic 2 standardG :=
  (quadHermite_lp.const_mul _).add (raisedTail_lp.const_mul _)

theorem halfQuadratic_eq (x : ℝ) :
    halfQuadratic x = (x^2-1)/(2*π) - (x*oddGaussianTail x-deriv oddGaussianTail x)/√π := by
  rw [halfQuadratic,quadHermite,raisedTail,halfUnit_sq,halfUnit_eq,(dOddGaussianTail x).deriv,
    tailSlope]
  ring

theorem halfQuadratic_moment :
    (∫ x, halfQuadratic x^2 ∂standardG) =
      1/(3*π) + 2/(π^2*√3) - 3/(2*π^2) := by
  unfold halfQuadratic
  rw [gaussian_square_mix quadHermite_lp raisedTail_lp,quadHermite_second,raisedTail_quad,
    raisedTail_identity,tailSlope_second,oddGaussianTail_moment,neg_sq,halfUnit_sq]
  have e : 2*(1/π/2)* -halfUnit*(2*halfUnit) = -2/π^2 := by
    linear_combination (-2/π)*halfUnit_sq
  rw [e]
  norm_num
  ring

theorem halfQuadratic_bound : (∫ x, halfQuadratic x ^ 2 ∂standardG) < 0.267^2 := by
  have h1 : 1/π ≤ (0.31831:ℝ) := by
    rw [div_le_iff₀ pi_pos]
    linarith only [Real.pi_gt_d20]
  have h2 : 0.3183 ≤ 1/π := by
    rw [le_div_iff₀ pi_pos]
    linarith only [Real.pi_lt_d20]
  have h3 : (2:ℝ)/√3 ≤ 1.15471 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<√3)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg (3:ℝ)]
  rw [halfQuadratic_moment,show 1/(3*π)+2/(π^2*√3)-3/(2*π^2) =
    (1/π)/3+(2/√3-3/2)*(1/π)^2 by ring]
  have h4 := pow_le_pow_left₀ (by norm_num) h2 2
  linarith only [h1,h4,mul_le_mul_of_nonneg_right h3 (sq_nonneg (1/π))]

theorem halfQuadratic_even (x : ℝ) : halfQuadratic (-x) = halfQuadratic x := by
  simp only [halfQuadratic,quadHermite,raisedTail,neg_sq,oddGaussianTail_odd,neg_mul_neg,
    tailSlope_eq]

end
end V8.RealModel
