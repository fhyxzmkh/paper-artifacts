import V8Math.SignalScalar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem signed_small_cosh {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.0003) :
    √(Real.cosh d-1) ≤ 0.708*d := by
  have h := (tilt_factor_bound hd (by linarith)).1
  have h1 : Real.exp d-1 ≤ 1.001*d := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-d)
    nlinarith
  have h2 : 1-Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
  have h3 := mul_le_mul h1 h2 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)))
    (by positivity)
  have h4 : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [Real.sqrt_le_iff,Real.cosh_eq]
  exact ⟨by positivity,by linarith only [h3,h4,sq_nonneg d]⟩

theorem signed_pairJ_change_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015) :
    |(∫ x, pairJ (x+pairOffset t) ∂standardG) - 4/3| ≤ 2.11*t^2 := by
  have h1 := pairOffset_bound t
  have ht2 := pow_le_pow_left₀ ht.le he 2
  have h2 := signed_small_cosh (sq_nonneg (pairOffset t)) (by linarith)
  have h3 : √(16*(1/5+1/2+1/3-25/36)) ≤ 2.33 := Real.sqrt_le_iff.mpr (by norm_num)
  refine (pairJ_change _).trans ((mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity)).trans ?_)
  linarith only [h1,sq_nonneg t]

theorem signed_pairWeight_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015) :
    (∫ x, pairWeight t (x+pairOffset t)^2 ∂standardG) ≤ pairPolynomial t := by
  have h2 : (∫ x, pairJ (x+pairOffset t) ∂standardG) ≤ 4/3+2.11*t^2 :=
    by linarith only [(abs_le.mp (signed_pairJ_change_bound ht he)).2]
  have h3 := pairCross_nonneg (pairOffset_pos ht).le
  have h4 : (∫ x, pairQ (x+pairOffset t)^2 ∂standardG) ≤ 1 := by
    have hq (x) : |pairQ x ^ 2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (pairQ_bound _)
    have h := integral_mono (bounded_shift_int (pairQ_meas.pow_const (2:ℕ)) hq (pairOffset t))
      (integrable_const (1:ℝ)) (fun x => (le_abs_self _).trans (hq _))
    rwa [integral_const,probReal_univ,one_smul] at h
  rw [pairWeight_integral,pairPolynomial]
  have h1 := pair_linear_term ht
  rw [neg_div] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg t),
    mul_nonneg (by positivity : 0 ≤ t^3) h3,mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ t^4)]

theorem signed_pairPolynomial_algebra {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015) :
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

/-- Second moment of the standardized pair likelihood in the signed comparison. -/
theorem signed_capPhi_pair {t : ℝ} (ht : 0 < t) (he : t ≤ 0.015) :
    capPhi (signalC t 1) 2 ≤ 1+0.0609*t^2 := by
  have h1 := mul_le_mul_of_nonneg_left ((signed_pairWeight_bound ht he).trans
    (signed_pairPolynomial_algebra ht he)) (Real.exp_pos (pairOffset t ^ 2)).le
  have ht2 := pow_le_pow_left₀ ht.le he 2
  have hu : pairOffset t ^ 2 ≤ 1/2 := by linarith [pairOffset_bound t]
  have h2 : Real.exp (pairOffset t ^ 2) * (1-pairOffset t ^ 2) ≤ 1 := by
    rw [mul_comm]
    exact (tilt_factor_bound (sq_nonneg (pairOffset t)) hu).1
  rw [capPhi_pair]
  apply h1.trans
  rw [← mul_assoc]
  have hcap : capPert t ≤ 0.0609*t^2 := by
    rw [capPert]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  have h3 : Real.exp (pairOffset t^2) * (1-pairOffset t^2) * (1+capPert t) ≤ 1+capPert t :=
    mul_le_of_le_one_left (by unfold capPert; positivity) h2
  linarith

end
end V8.RealModel


