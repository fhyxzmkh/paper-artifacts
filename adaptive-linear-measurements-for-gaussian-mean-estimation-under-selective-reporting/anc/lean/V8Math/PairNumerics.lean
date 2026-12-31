import V8Math.PairLinear

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pairPolynomial (t : ℝ) := 1+(4/3-8/π)*t^2+(8/(3*π^2)+2.11+1)*t^4

theorem pairPolynomial_algebra {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    pairPolynomial t ≤ (1-pairOffset t^2)*(1+capPert t) := by
  have ht2 := pow_le_pow_left₀ ht.le he 2
  have h1 : (8:ℝ)/(3*π^2) ≤ 0.271 := by
    rw [div_le_iff₀ (by positivity : 0 < 3*π^2)]
    nlinarith only [Real.pi_gt_d20,sq_nonneg (π-3.14)]
  have hc : 8/(3*π^2)+2.11+1 + 4/π*(0.060094+3.5*t^2) ≤ 3.5 := by
    have hh : 4/π ≤ 1.274 := by rw [div_le_iff₀ pi_pos];linarith only [Real.pi_gt_d20]
    linarith only [h1,ht2,mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ 0.060094+3.5*t^2)]
  have hd : 4/3-4/π ≤ 0.060094 := pairScoreVariance_band.2.le
  rw [pairPolynomial,pairOffset_sq,capPert,show 8/π = 2*(4/π) by ring,
    show 4*t^2/π = 4/π*t^2 by ring]
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ t^4),
    mul_le_mul_of_nonneg_right hd (sq_nonneg t)]

theorem pairPolynomial_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    Real.exp (4*t^2/π)*pairPolynomial t ≤ 1+capPert t := by
  rw [← pairOffset_sq]
  refine (mul_le_mul_of_nonneg_left (pairPolynomial_algebra ht he) (Real.exp_pos _).le).trans ?_
  have hu : pairOffset t^2 ≤ 1/2 := by nlinarith [pairOffset_bound t]
  have hx := (tilt_factor_bound (sq_nonneg (pairOffset t)) hu).1
  rw [← mul_assoc,mul_comm (Real.exp _)]
  exact mul_le_of_le_one_left (by unfold capPert;positivity) hx

end
end V8.RealModel
