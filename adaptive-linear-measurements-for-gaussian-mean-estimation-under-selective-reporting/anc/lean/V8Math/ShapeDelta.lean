import V8Math.BandOrigin
import V8Math.FourthLp

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ε : ℝ} {h : ℝ → ℝ}

theorem sign_abs_identity (x : ℝ) : x*signStep x = |x| := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [signStep,hx,not_lt.mpr hx.le,abs_of_neg hx]
  · simp [hx]
  · simp [signStep,hx,abs_of_pos hx]

theorem standardG_abs : (∫ x, |x| ∂standardG) = capBiasUnit := by
  simp_rw [← sign_abs_identity]
  exact signStep_first

theorem BandShape.bias_bound (hh : BandShape h) : |shapeBias h| ≤ 1 := by
  rw [shapeBias,abs_div,abs_of_pos biasUnit_pos,div_le_iff₀ biasUnit_pos,one_mul]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi := hh.uniform.mul_integrable hh.meas std_fourLp.integrable
  apply le_trans _ (le_of_eq standardG_abs)
  apply integral_mono hi.norm std_fourLp.integrable.abs
  intro x
  dsimp only
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hh.bound x)

theorem BandShape.delta_identity (hh : BandShape h) (x : ℝ) :
    |x| * |h x - signStep x| = |x|-x*h x := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hh.bound x)
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [abs_of_neg hx,signStep,ite_eq_right (not_lt.mpr hx.le),ite_eq_left hx,
      abs_of_nonneg (by linarith : 0 ≤ h x - (-1))]
    ring
  · simp [hx]
  · rw [abs_of_pos hx,signStep,ite_eq_left hx,abs_of_nonpos (sub_nonpos.mpr hu)]
    ring

theorem BandShape.delta_weight (hh : BandShape h) :
    UniformBound (fun x => |h x-signStep x|) :=
  ⟨2,by norm_num,fun x => by
    rw [abs_abs]
    exact (abs_sub _ _).trans (by linarith [hh.bound x,signStep_bound x])⟩

theorem BandShape.delta_meas (hh : BandShape h) : Measurable (fun x => |h x-signStep x|) :=
  continuous_abs.measurable.comp (hh.meas.sub signStep_meas)

theorem BandShape.delta_first (hh : BandShape h) :
    (∫ x, |x| * |h x-signStep x| ∂standardG) = capBiasUnit*(1-shapeBias h) := by
  have hi := hh.uniform.mul_integrable hh.meas std_fourLp.integrable
  simp_rw [hh.delta_identity]
  rw [integral_sub std_fourLp.integrable.abs hi,standardG_abs,shapeBias,mul_sub,
    mul_div_cancel₀ _ biasUnit_pos.ne',mul_one]

theorem quadratic_cutoff (he : 0 < ε) (x : ℝ) :
    x^2 ≤ |x|/ε + ε^4*x^6 := by
  by_cases hu : ε*|x| ≤ 1
  · have hv : x^2 ≤ |x|/ε := by
      rw [le_div_iff₀ he,← sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_right hu (abs_nonneg x)]
    exact hv.trans (le_add_of_nonneg_right (by positivity))
  · have hh : 1 ≤ (ε*|x|)^4 := one_le_pow₀ (lt_of_not_ge hu).le
    rw [mul_pow,Even.pow_abs (by decide : Even 4)] at hh
    apply le_add_of_nonneg_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x)]

theorem BandShape.delta_second (hh : BandShape h) (he : 0 < ε) :
    (∫ x, x^2*|h x-signStep x| ∂standardG) ≤ capBiasUnit*(1-shapeBias h)/ε + 30*ε^4 := by
  have hi := hh.delta_weight.mul_integrable hh.delta_meas standardG_memLp.integrable_sq
  have hj := hh.delta_weight.mul_integrable hh.delta_meas std_fourLp.integrable.abs
  have hk := (standardG_power_int 6).const_mul (2*ε^4)
  have hm (x : ℝ) : x^2*|h x-signStep x| ≤ |x| * |h x-signStep x|/ε + (2*ε^4)*x^6 := by
    have ht : |h x-signStep x| ≤ 2 := (abs_sub _ _).trans
      (by linarith [hh.bound x,signStep_bound x])
    apply (mul_le_mul_of_nonneg_right (quadratic_cutoff he x) (abs_nonneg _)).trans
    rw [add_mul,div_mul_eq_mul_div]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ ε^4*x^6)).trans (le_of_eq (by ring)))
  have hl : Integrable (fun x => |x| * |h x-signStep x|/ε + (2*ε^4)*x^6) standardG :=
    (hj.div_const _).add hk
  refine (integral_mono hi hl hm).trans ?_
  rw [integral_add (hj.div_const _) hk,integral_div,hh.delta_first,integral_const_mul,standardG_sixth]
  exact le_of_eq (by ring)

end
end V8.RealModel
