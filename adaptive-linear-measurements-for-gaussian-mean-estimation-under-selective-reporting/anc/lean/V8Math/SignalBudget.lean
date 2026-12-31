import V8Math.SignalEven

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem tilt_factor_bound {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/2) :
    (1-d)*Real.exp d ≤ 1 ∧ Real.exp d - 1 ≤ 2*d ∧ Real.cosh d - 1 ≤ d^2 := by
  have h : (1-d)*Real.exp d ≤ 1 := by
    have e : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    refine le_trans ?_ e.le
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-d)]) (Real.exp_pos d).le
  have h1 : 1 ≤ Real.exp d := Real.one_le_exp_iff.mpr hd
  have h2 : Real.exp d - 1 ≤ 2*d := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-d)
    nlinarith [mul_nonneg hd (show 0 ≤ 1-2*d by linarith)]
  have e : 2*(Real.cosh d-1) = (Real.exp d-1)*(1-Real.exp (-d)) := by
    rw [Real.cosh_eq]
    have he : Real.exp d*Real.exp (-d) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith
  have h3 : 1-Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
  have h4 := mul_le_mul h2 h3 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)))
    (by positivity)
  exact ⟨h,h2,by linarith⟩

theorem oddGaussianTail_small {t : ℝ} (ht : 0 ≤ t) (he : t ≤ 0.01) :
    0.6366*t ≤ oddGaussianTail (t*capBiasUnit) ∧
      oddGaussianTail (t*capBiasUnit) ≤ 0.63662*t := by
  have hb := biasUnit_pos
  obtain ⟨h1,h2,_,h3⟩ := biasUnit_bounds
  have hu : 0 ≤ t*capBiasUnit := by positivity
  have hs : (t*capBiasUnit)^2 ≤ 0.01^2 :=
    pow_le_pow_left₀ hu ((mul_le_of_le_one_right ht h3).trans he) _
  obtain ⟨hl,hh⟩ := oddGaussianTail_bounds hu
  have h0 : 0.63661977*t ≤ capBiasUnit*(t*capBiasUnit) := by
    linarith [mul_le_mul_of_nonneg_right h1 ht]
  have hL := mul_le_mul h0 (show 1-(0.01:ℝ)^2/6 ≤ 1-(t*capBiasUnit)^2/6 by linarith)
    (by norm_num) (by positivity)
  exact ⟨(by linarith : 0.6366*t ≤ 0.63661977*t*(1-0.01^2/6)).trans (hL.trans hl),
    hh.trans (by linarith [mul_le_mul_of_nonneg_right h2 ht])⟩

theorem signalExcess_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    (∫ y, signalExcess t y ^2 ∂standardG) ≤ (0.605*t)^2 := by
  let d := (t*capBiasUnit)^2
  have hb := biasUnit_bounds.2.1
  have hd : d ≤ 0.63662*t^2 := by
    unfold d
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hdu : d ≤ 0.0001 := by nlinarith
  have h0 : 0 ≤ d := sq_nonneg _
  have h1 := (tilt_factor_bound h0 (by linarith)).1
  have h2 := mul_le_mul_of_nonneg_left (oddGaussianTail_small ht.le he).1 ht.le
  have h3 := mul_le_mul_of_nonneg_right hdu (sq_nonneg t)
  have h4 : 1+t^2-2*t*oddGaussianTail (t*capBiasUnit) ≤ (1-d)*(1+(0.605*t)^2) := by
    linarith only [hd,h2,h3,sq_nonneg t]
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos d).le
  have hp : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  rw [signalExcess_second hp]
  apply sub_le_iff_le_add.mpr
  apply h5.trans
  rw [← mul_assoc,mul_comm (Real.exp d),add_comm (((0.605:ℝ)*t)^2)]
  exact mul_le_of_le_one_left (by positivity) h1

theorem signalEven_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    (∫ y, signalEven t y ^2 ∂standardG) ≤ 0.65*t^3 := by
  let d := (t*capBiasUnit)^2
  have h0 : 0 ≤ d := sq_nonneg _
  have hd : d ≤ t^2 := pow_le_pow_left₀ (mul_nonneg ht.le biasUnit_pos.le)
    (mul_le_of_le_one_right ht.le biasUnit_bounds.2.2.2) _
  obtain ⟨hl,hu⟩ := oddGaussianTail_small ht.le he
  have ha := (tilt_factor_bound h0 (by nlinarith)).2.2
  have hs : 0 ≤ Real.sinh d := Real.sinh_nonneg_iff.mpr h0
  have hc := mul_le_mul_of_nonneg_right (show t^2 ≤ 2*t*oddGaussianTail (t*capBiasUnit) by
    nlinarith) hs
  have hh : 0 ≤ oddGaussianTail (t*capBiasUnit) := by linarith
  have hf := mul_le_of_le_one_right (mul_nonneg (sq_nonneg t) hh)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0))
  have hh' := mul_le_mul_of_nonneg_left hu (sq_nonneg t)
  have hpow : d^2 ≤ 0.01*t^3 := by
    have h1 := pow_le_pow_left₀ h0 hd 2
    linarith only [h1,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ t^3)]
  rw [signalEven_second ht (by linarith)]
  change Real.cosh d - 1 + t^2*Real.sinh d - 2*t*oddGaussianTail (t*capBiasUnit)*Real.sinh d +
    t^2*oddGaussianTail (t*capBiasUnit)*Real.exp (-d) ≤ _
  linarith only [ha,hc,hf,hh',hpow,show 0 ≤ t^3 by positivity]

end
end V8.RealModel
