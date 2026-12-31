import V8Math.RampBracket

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millFlux (t d x : ℝ) := ∫ y in Ioi x, y ∂millSignal t d
def millKappa (t d x : ℝ) := millFlux t d x / rampPDF t d x

variable {t d z : ℝ}

theorem millFlux_shift (ht : |t| ≤ 0.012) (d z : ℝ) :
    millFlux t d (z+t*millBeta d) =
    ∫ y in Ioi z, (y+t*millBeta d)*rampWeight t d y ∂standardG := by
  rw [millFlux,← integral_indicator measurableSet_Ioi,
    mill_shift_integral ht d (measurable_id'.indicator measurableSet_Ioi),
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  by_cases hy : z < y <;> simp [hy]

theorem millFlux_tail (ht : |t| ≤ 0.012) (d z : ℝ) :
    millFlux t d (z+t*millBeta d) =
    phi z+t*millBeta d*Q z-t*(∫ y in Ioi z, y*millRamp d y ∂standardG)-
        t^2*millBeta d*rampMassTail d z := by
  let a := t*millBeta d
  have hi := standardG_memLp.integrable (by norm_num)
  have hh := millRamp_shape d
  have hj : Integrable (fun y => y+a) standardG := hi.add (integrable_const _)
  have hk := (hh.uniform.mul_integrable hh.meas hi).const_mul t
  have hl : Integrable (fun y => y+a-t*(y*millRamp d y)) standardG := hj.sub hk
  have hm := hh.int.const_mul (t^2*millBeta d)
  have he (y : ℝ) : (y+t*millBeta d)*rampWeight t d y =
      y+a-t*(y*millRamp d y)-t^2*millBeta d*millRamp d y := by
    unfold a rampWeight;ring
  rw [millFlux_shift ht]
  simp_rw [he]
  rw [integral_sub hl.integrableOn hm.integrableOn,integral_sub hj.integrableOn hk.integrableOn,
    integral_add hi.integrableOn (integrable_const _),integral_const_mul,integral_const_mul,
    standard_upper_first,setIntegral_const,smul_eq_mul,real_tail,sub_zero,rampMassTail]
  rw [integral_const_mul]
  ring

theorem millFlux_defect (ht : |t| ≤ 0.012) (hd : 0 < d) (hz : 0 ≤ z) :
    millFlux t d (z+t*millBeta d) - rampPDF t d (z+t*millBeta d) =
      t*(millBeta d*Q z-rampSlopeTail d z)-t^2*millBeta d*rampMassTail d z := by
  rw [millFlux_tail ht,rampPDF,add_sub_cancel_right,rampWeight,ramp_tail_ibp hd hz,
    ramp_slope_tail d hz]
  ring

theorem millKappa_right (ht : |t| ≤ 0.012) (hd : 0 < d) (hz : 0 ≤ z) :
    |millKappa t d (z+t*millBeta d)-1| ≤ 1.025*0.012 := by
  have hp := rampPDF_pos ht d (z+t*millBeta d)
  rw [millKappa,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,
    millFlux_defect ht hd hz,rampPDF,add_sub_cancel_right]
  exact ramp_numeric_bracket ht hd hz

end
end V8.RealModel
