import V8Math.WindowBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def windowL : ℝ := 3/√8
def winK₀ : ℝ := 32*(windowL-1)/(3*π)
def winK₁ : ℝ := 32*(windowL^3-1)/(27*π)
def winK₂ : ℝ := 16/(81*π)*(4/5*(windowL^5-1) - 1/3*(windowL^3-1))

theorem windowL_sq : windowL^2 = 9/8 := by
  rw [windowL,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem windowL_bounds : 1.06066017177 ≤ windowL ∧ windowL ≤ 1.06066017178 := by
  have hp : 0 < windowL := by unfold windowL; positivity
  constructor <;> nlinarith only [hp,windowL_sq]

theorem windowL_three : windowL^3 = 9/8*windowL := by
  rw [pow_succ,windowL_sq]

theorem windowL_five : windowL^5 = (9/8)^2*windowL := by
  rw [show 5=2*2+1 from rfl,pow_succ,pow_mul,windowL_sq]

theorem winK₀_le : winK₀ ≤ 0.205959813 := by
  rw [winK₀,div_le_iff₀ (by positivity)]
  linarith only [windowL_bounds.2,Real.pi_gt_d20]

theorem winK₁_ge : 0.072901996 ≤ winK₁ := by
  rw [winK₁,le_div_iff₀ (by positivity),windowL_three]
  linarith only [windowL_bounds.1,Real.pi_lt_d20]

theorem winK₂_le : winK₂ ≤ 0.013172792 := by
  rw [winK₂,div_mul_eq_mul_div,div_le_iff₀ (by positivity),windowL_five,windowL_three]
  linarith only [windowL_bounds.2,Real.pi_gt_d20]

theorem pairScoreVariance_sharp : 0.060093788 ≤ pairScoreVariance := by
  rw [pairScoreVariance,le_sub_comm,div_le_iff₀ pi_pos]
  linarith only [Real.pi_gt_d20]

theorem capW_coeff (v : ℝ) :
    capW v ≤ winK₀*v^2-winK₁*v^4+winK₂*v^6 := by
  apply (capW_upper v).trans
  unfold winK₀ winK₁ winK₂ windowL windowP
  exact le_of_eq (by ring)

theorem window_gap_pos : winK₀/4 + winK₂/64 < pairScoreVariance := by
  linarith only [winK₀_le,winK₂_le,pairScoreVariance_sharp]

def gainPolynomial (a b c d v : ℝ) := a-b*v^2+c*v^4-d*v^6

def windowGap (v : ℝ) := gainPolynomial pairScoreVariance winK₀ winK₁ winK₂ v

def windowLow (v : ℝ) :=
  gainPolynomial 0.060093788 0.205959813 0.072901996 0.013172792 v

theorem windowGap_bounds (v : ℝ) :
    windowLow v ≤ windowGap v ∧ windowGap v ≤ pairScoreVariance - capW v := by
  unfold windowLow windowGap gainPolynomial
  constructor
  · gcongr
    · exact pairScoreVariance_sharp
    · exact winK₀_le
    · exact winK₁_ge
    · exact winK₂_le
  · linarith only [capW_coeff v]

theorem windowLow_positive {v : ℝ} (hv : |v| ≤ 1/2) : 0 < windowLow v := by
  have h2 : v^2 ≤ 1/4 := by nlinarith [sq_abs v,abs_nonneg v]
  have h6 : v^6 ≤ 1/64 := by
    rw [show 6 = 2*3 from rfl,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h2 3).trans (by norm_num)
  unfold windowLow gainPolynomial
  linarith only [h2,h6,show 0 ≤ v^4 by positivity]

end
end V8.RealModel
