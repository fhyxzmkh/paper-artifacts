import V8Math.HalfRemainder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t : ℝ}

theorem halfLead_odd (x : ℝ) : halfLead (-x) = -halfLead x := by
  rw [halfLead,halfLead,half_raw_eq,half_raw_eq,oddGaussianTail_odd]
  ring

theorem halfLead_orthogonal :
    (∫ x, halfLead x * halfQuadratic x ∂standardG) = 0 := by
  have hl : Measurable halfLead := by
    have h := oddGaussianTail_meas
    rw [show halfLead = fun x => capBiasUnit*halfNoise*x - oddGaussianTail x from funext half_raw_eq]
    fun_prop
  have hq : Measurable halfQuadratic := by
    have h := oddGaussianTail_meas
    have hs := tailSlope_meas
    unfold halfQuadratic quadHermite raisedTail
    fun_prop
  exact integral_odd_standardG (hl.mul hq) (fun x => by
    rw [halfLead_odd,halfQuadratic_even,neg_mul])

theorem halfPoly_energy (t : ℝ) :
    gNorm (halfPoly t)^2 = t^2*pairScoreVariance/4 + t^4*gNorm halfQuadratic ^ 2 := by
  rw [gNorm_sq,gNorm_sq]
  unfold halfPoly
  rw [gaussian_square_mix halfLead_lp halfQuadratic_lp,halfLead_orthogonal,
    ← pairScoreVariance_eq]
  unfold halfLead
  ring

theorem halfPoly_bound (ht : 0 < t) (he : t ≤ 0.01) : gNorm (halfPoly t) ≤ 0.123*t := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [halfPoly_energy]
  have ht' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le he 2) (sq_nonneg t)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gNorm_nonneg _) halfQuadratic_norm 2)
    (show 0 ≤ t^4 by positivity)
  linarith only [hq,ht',mul_le_mul_of_nonneg_left pairScoreVariance_band.2.le (sq_nonneg t),
    sq_nonneg t]

theorem signalNorm_half (t : ℝ) :
    signalNorm t (1/2) ≤ gNorm (halfPoly t) + gNorm (halfRest t) := by
  have h : signalNorm t (1/2) = gNorm (gaussianAverage halfNoise halfNoise (signalExcess t)) := by
    rw [signalNorm,gNorm,show (1:ℝ)-1/2=1/2 by norm_num]
    rfl
  have he : gaussianAverage halfNoise halfNoise (signalExcess t) =
      fun x => halfPoly t x + halfRest t x := funext (half_expansion _)
  rw [h,he]
  exact gNorm_add (halfPoly_lp t) (halfRest_lp t)

theorem signalNorm_half_energy (ht : 0 < t) (he : t ≤ 0.01) :
    (2*signalNorm t (1/2))^2 ≤ (pairScoreVariance+1.1*t^2)*t^2 := by
  have hu := (signalNorm_half t).trans
    (add_le_add (le_refl _) (halfRest_bound ht he))
  have hu2 := pow_le_pow_left₀ (show 0 ≤ signalNorm t (1/2) from Real.sqrt_nonneg _) hu 2
  have hb := mul_le_mul_of_nonneg_right (halfPoly_bound ht he) (show 0 ≤ t^3 by positivity)
  have ht' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le he 2) (show 0 ≤ t^4 by positivity)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gNorm_nonneg _) halfQuadratic_norm 2)
    (show 0 ≤ t^4 by positivity)
  linarith only [hu2,halfPoly_energy t,hb,hq,ht', show 0 ≤ t^4 by positivity]

theorem signal_first_pair (ht : 0 < t) (he : t ≤ 0.01) :
    2*signalNorm t (1/2) ≤ 0.246*t :=
  signal_lead_two ht he (signalNorm_half_energy ht he)

theorem signal_first_high (ht : 0 < t) (he : t ≤ 0.01) {k : ℝ} (hk : 3 ≤ k) :
    k*signalNorm t (1/k) ≤ 0.202*t :=
  signal_lead_high ht he hk (signalNorm_half_energy ht he)

end
end V8.RealModel
