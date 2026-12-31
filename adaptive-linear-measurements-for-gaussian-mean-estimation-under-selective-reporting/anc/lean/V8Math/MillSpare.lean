import V8Math.MillScore

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev MillLaw (P : Measure ℝ) := DensityCeiling P standardG 1.012

theorem BandShape.mill (h : ℝ → ℝ) (hh : BandShape h) : MillLaw (shapeLaw 0.012 h) := by
  have ht := hh.exact_ceiling (by norm_num : (0:ℝ) ≤ 0.012)
  rwa [show (1+0.012:ℝ) = 1.012 by norm_num] at ht

theorem mill_shift_small {z : ℝ} (hz : |z| ≤ 2.25) : |millUnit*z| ≤ 0.022 := by
  rw [abs_mul,abs_of_pos millUnit_pos]
  exact (mul_le_mul millUnit_bounds.2 hz (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem mill_abs_shift (t : ℝ) : capBiasUnit ≤ ∫ x, |x-t| ∂standardG := by
  have hi := sign_shape.uniform.mul_integrable signStep_meas std_fourLp.integrable
  have hj : Integrable (fun x => |x-t|) standardG := (std_fourLp.integrable.sub (integrable_const _)).abs
  have h (x : ℝ) : x*signStep x-t*signStep x ≤ |x-t| := by
    rw [← sub_mul]
    exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (signStep_bound _))
  have he := integral_mono (hi.sub' (signStep_integrable.const_mul t)) hj h
  rwa [integral_sub hi (signStep_integrable.const_mul t),integral_const_mul,
    signStep_first,signStep_integral,mul_zero,sub_zero] at he

def millSpare (t x : ℝ) := millScore (x-t)

theorem millSpare_meas (t : ℝ) : Measurable (millSpare t) :=
  millScore_meas.comp (measurable_id'.sub_const _)

variable {P : Measure ℝ} {t : ℝ}

theorem millSpare_lp (hp : MillLaw P) (t : ℝ) : MemLp (millSpare t) 2 P :=
  hp.lp (millScore_lp (measurable_id'.sub_const _) (standardG_memLp.sub (memLp_const _)))

theorem millSpare_second (hp : MillLaw P) (ht : |t| ≤ 0.022) :
    (∫ x, millSpare t x^2 ∂P) ≤ 1 := by
  have hg := gain_single_lp (-t)
  have hj := (gain_single_gaussian (-t)).2
  have hl (x : ℝ) : millSpare t x^2 ≤ rawSignScore (x+ -t)^2 :=
    sq_le_sq.mpr (millScore_smaller _)
  apply (integral_mono (millSpare_lp hp t).integrable_sq (hp.lp hg).integrable_sq hl).trans
  apply (hp.integral hg.integrable_sq (fun _ => sq_nonneg _)).trans
  unfold signVariance at hj
  have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at he
  linarith only [hj,he,biasUnit_bounds.1]

theorem millSpare_abs [IsProbabilityMeasure P] (hp : MillLaw P) (ht : |t| ≤ 0.022) :
    (∫ x, |millSpare t x| ∂P) ≤ 1 := by
  have he : rms P (millSpare t) ≤ 1 :=
    le_of_sq_le_sq (by rw [rms_sq,one_pow];exact millSpare_second hp ht) zero_le_one
  exact RmsBound.abs_mean ⟨millSpare_lp hp t,he⟩

end
end V8.RealModel
