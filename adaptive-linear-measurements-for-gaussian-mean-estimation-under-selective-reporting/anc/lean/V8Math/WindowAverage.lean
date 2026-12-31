import V8Math.WindowNumbers

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def windowAverage (a b c d : ℝ) :=
  a+(-b-a/2)/(4*3)+(c+b/2+a/8)/(4^2*5)+(-d-c/2-b/8-a/48)/(4^3*7)
    +(d/2+c/8+b/48)/(4^4*9)+(-d/8-c/48)/(4^5*11)+(d/48)/(4^6*13)

theorem window_average_exact (a b c d : ℝ) :
    (∫ v in (-1/2:ℝ)..1/2, gainPolynomial a b c d v * lowerCubic (v^2/2)) =
      windowAverage a b c d := by
  have he (v : ℝ) : gainPolynomial a b c d v * lowerCubic (v^2/2) =
      a*v^0 + (-b-a/2)*v^2 + (c+b/2+a/8)*v^4 + (-d-c/2-b/8-a/48)*v^6 +
      (d/2+c/8+b/48)*v^8 + (-d/8-c/48)*v^10 + (d/48)*v^12 := by
    unfold gainPolynomial lowerCubic
    ring
  simp_rw [he]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow]
  unfold windowAverage
  norm_num
  ring

theorem window_average_monotone {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) (hc : c₁ ≤ c₂) (hd : d₂ ≤ d₁) :
    windowAverage a₁ b₁ c₁ d₁ ≤ windowAverage a₂ b₂ c₂ d₂ := by
  unfold windowAverage
  linarith only [ha,hb,hc,hd]

def windowCorrection := phi 0 * windowAverage pairScoreVariance winK₀ winK₁ winK₂

theorem window_average_lower :
    0.13716510 < 2*pairScoreVariance + windowCorrection := by
  have h := window_average_monotone pairScoreVariance_sharp winK₀_le winK₁_ge winK₂_le
  have hp : 0.39894228 ≤ phi 0 := by
    linarith only [capBiasUnit_density,biasUnit_bounds.2.2.1]
  have hi := mul_le_mul hp h (by norm_num [windowAverage]) (phi_pos _).le
  unfold windowCorrection
  unfold windowAverage at hi ⊢
  linarith only [hi,pairScoreVariance_sharp]

theorem lowerCubic_window {v : ℝ} (hv : |v| ≤ 1/2) : 0 < lowerCubic (v^2/2) := by
  have h : 0 ≤ v^2/2 := by positivity
  have he : v^2/2 ≤ 1/8 := by nlinarith [sq_abs v,abs_nonneg v]
  have hc := pow_le_pow_left₀ h he 3
  unfold lowerCubic
  linarith only [hc,he,sq_nonneg (v^2/2)]

theorem windowGain_lower_point {v : ℝ} (hv : |v| ≤ 1/2) :
    phi 0*(windowGap v * lowerCubic (v^2/2)) ≤ phi v * (pairScoreVariance-capW v) := by
  have hp := (windowLow_positive hv).le.trans (windowGap_bounds v).1
  have he : phi v = phi 0 * Real.exp (-(v^2/2)) := by simp [phi_eq,neg_div]
  rw [he,mul_assoc,mul_comm (windowGap v)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (cubic_lower_exp (by positivity)) (windowGap_bounds v).2 hp (Real.exp_pos _).le)
    (phi_pos _).le

end
end V8.RealModel
