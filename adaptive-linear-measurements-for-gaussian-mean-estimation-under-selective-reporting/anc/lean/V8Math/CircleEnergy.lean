import V8Math.CircleFlux

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {F : ℂ → ℂ} {q : ℝ}

theorem circleFlux_integral (h : Differentiable ℂ F) (hq : 2 ≤ q) (r : ℝ) :
    circleFlux F q r = 2*q * ∫ u in (0:ℝ)..r, u*circleEnergy F q u := by
  have hc : Continuous (fun u => 2*q*u*circleEnergy F q u) :=
    (continuous_const.mul continuous_id).mul (circleEnergy_cont h hq)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => circleFlux_deriv h hq u) (hc.intervalIntegrable 0 r)
  rw [circleFlux_zero,sub_zero] at he
  simp_rw [mul_assoc (2*q) _ (circleEnergy _ _ _)] at he
  rw [intervalIntegral.integral_const_mul] at he
  exact he.symm

theorem circleSlope_flux (F : ℂ → ℂ) (q r : ℝ) :
    r * circleSlope F q r = 2*q * circleFlux F q r := by
  rw [circleSlope,circleFlux,angleIntegral,angleIntegral,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  unfold radiusFlux
  ring

theorem circleSlope_positiveRadius (h : Differentiable ℂ F) (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) :
    circleSlope F q r = 4*q^2/r * ∫ u in Ioo (0:ℝ) r, u*circleEnergy F q u := by
  have he := circleSlope_flux F q r
  rw [circleFlux_integral h hq,intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo] at he
  apply mul_left_cancel₀ hr.ne'
  rw [he]
  field_simp
  ring

theorem circlePower_integral (h : Differentiable ℂ F) (h0 : F 0 = 1) (hq : 2 ≤ q)
    {r : ℝ} (hr : 0 ≤ r) :
    circlePower F q r = 2*π + ∫ u in Ioo (0:ℝ) r, circleSlope F q u := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => circlePower_deriv h hq u)
    ((circleSlope_cont h hq).intervalIntegrable 0 r)
  rw [circlePower_zero h0,intervalIntegral.integral_of_le hr,integral_Ioc_eq_integral_Ioo] at he
  linarith

theorem diskDensity_nonneg (F : ℂ → ℂ) (q : ℝ) (z : ℂ) :
    0 ≤ diskDensity F q z :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _)

theorem circleEnergy_nonneg (F : ℂ → ℂ) (q r : ℝ) : 0 ≤ circleEnergy F q r := by
  rw [circleEnergy,angleIntegral_eq]
  exact integral_nonneg (fun _ => diskDensity_nonneg _ _ _)

theorem circleSlope_nonneg (h : Differentiable ℂ F) (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) :
    0 ≤ circleSlope F q r := by
  rw [circleSlope_positiveRadius h hq hr]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo
    (fun u hu => mul_nonneg hu.1.le (circleEnergy_nonneg _ _ _)))

end
end V8.RealModel
