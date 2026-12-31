import V8Math.MillDefect

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {h : ℝ → ℝ}

theorem mill_bias_second (hh : BandShape h) :
    |∫ x, x^2*h x ∂standardG| ≤ 2*capBiasUnit*√(1-shapeBias h) := by
  have hi := hh.uniform.mul_integrable hh.meas standardG_memLp.integrable_sq
  have hj := sign_shape.uniform.mul_integrable signStep_meas standardG_memLp.integrable_sq
  have he (x : ℝ) : x^2 * |h x-signStep x| = |x^2*h x-x^2*signStep x| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg x)]
  have ht := mill_second_defect hh
  simp_rw [he] at ht
  rw [← sub_zero (∫ x, x^2*h x ∂standardG),← signStep_second,← integral_sub hi hj]
  exact abs_integral_le_integral_abs.trans ht

theorem mill_report_second (hh : BandShape h) :
    (∫ x, x^2 ∂shapeLaw 0.012 h) ≤ 1+0.02*√(1-shapeBias h) := by
  rw [hh.expect mill_band standardG_memLp.integrable_sq,standardG_second]
  have hb : capBiasUnit ≤ 0.8 := by nlinarith [biasUnit_bounds.2.1]
  have hm := (le_abs_self _).trans (mill_bias_second hh)
  linarith only [hm,mul_le_mul_of_nonneg_right hb (sqrt_nonneg (1-shapeBias h)),
    sqrt_nonneg (1-shapeBias h)]

theorem mill_pilot_second (hp : MillPilot n) (hh : BandShape h) :
    (∫ y, pilotZ n 0.012 y^2 ∂pilotLaw n 0.012 h) =
      shapeBias h^2*(1-1/(n:ℝ))+pilotScale n 0.012*(∫ x, x^2 ∂shapeLaw 0.012 h) := by
  let _ := hh.prob mill_band
  have he (y : Fin n → ℝ) : pilotZ n 0.012 y = pilotCoeff n 0.012 * ∑ i, y i := by
    rw [pilotZ,rowRead,Finset.mul_sum]
  simp_rw [he,mul_pow]
  rw [integral_const_mul,copies_second measurable_id' (hh.lp mill_band) n,hh.mean mill_band,
    ← hp.coeff_scale]
  have h₁ := hp.npos
  have h₂ := biasUnit_pos
  unfold pilotCoeff
  generalize (∫ x, x^2 ∂shapeLaw 0.012 h) = S
  field_simp
  ring

theorem mill_pilot_variance (hp : MillPilot n) (hh : BandShape h) :
    (∫ y, (pilotZ n 0.012 y-shapeBias h)^2 ∂pilotLaw n 0.012 h) ≤
      pilotScale n 0.012*(1+0.02*√(1-shapeBias h)) := by
  let _ := hh.prob mill_band
  rw [mean_sq_center (mill_pilot_lp hh _),mill_pilot_second hp hh,mill_pilot_mean hp hh]
  have hn : 0 ≤ shapeBias h^2 * (1/(n:ℝ)) := by positivity
  linarith only [hn,mul_le_mul_of_nonneg_left (mill_report_second hh) hp.scale_pos.le]

theorem mill_var_small (hp : MillPilot n) (hr : 0 ≤ shapeBias h) :
    pilotScale n 0.012*(1+0.02*√(1-shapeBias h)) < 0.0112 := by
  have he : √(1-shapeBias h) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hu := mul_le_mul hp.scale.le
    (show 1+0.02*√(1-shapeBias h) ≤ 1.02 by linarith only [he]) (by positivity) (by norm_num)
  exact hu.trans_lt (by norm_num)

end
end V8.RealModel
