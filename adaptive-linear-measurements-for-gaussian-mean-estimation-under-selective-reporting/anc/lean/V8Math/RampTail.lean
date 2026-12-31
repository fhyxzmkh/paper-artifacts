import V8Math.RampFisher

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rampSlopeTail (d z : ℝ) := ∫ x in Ioi z, rampSlope d x ∂standardG
def rampMassTail (d z : ℝ) := ∫ x in Ioi z, millRamp d x ∂standardG

variable {d z : ℝ}

theorem ramp_tail_ibp (hd : 0 < d) (hz : 0 ≤ z) :
    (∫ x in Ioi z, x*millRamp d x ∂standardG) =
      millRamp d z*phi z + (Q z-Q (max z d))/d := by
  rcases le_total d z with h|h
  · have h₁ : EqOn (fun x : ℝ => x*millRamp d x) (fun x => x) (Ioi z) :=
      fun _ hx => by dsimp only; rw [millRamp_high hd (h.trans (le_of_lt hx)),mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi h₁,standard_upper_first,
      max_eq_left h,millRamp_high hd h]
    ring
  let f := fun x : ℝ => x^2/d-x
  have hi : Integrable (fun x => x^2/d) standardG := standardG_memLp.integrable_sq.div_const d
  have ih := standardG_memLp.integrable (by norm_num)
  have hf : Integrable f standardG := hi.sub ih
  have he : EqOn (fun x : ℝ => x*millRamp d x) (fun x => x^2/d-(Ioi d).indicator f x)
      (Ioi z) := by
    intro x hx
    dsimp only
    by_cases hh : d < x
    · rw [indicator_of_mem (mem_Ioi.mpr hh),millRamp_high hd hh.le]
      unfold f
      ring
    rw [indicator_of_notMem (show x ∉ Ioi d from hh),
      millRamp_mid hd (by rw [abs_of_nonneg (hz.trans (le_of_lt hx))];exact le_of_not_gt hh)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_sub hi.integrableOn (hf.indicator measurableSet_Ioi).integrableOn,
    setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right h]
  unfold f
  rw [integral_sub hi.integrableOn ih.integrableOn,integral_div,integral_div,standard_upper_first,
    standard_upper_second,standard_upper_second,millRamp_mid hd (by rwa [abs_of_nonneg hz])]
  field_simp
  ring

theorem ramp_slope_tail (d : ℝ) (hz : 0 ≤ z) :
    rampSlopeTail d z = (Q z-Q (max z d))/d := by
  have hi : Integrable ((Ioi d).indicator (fun _ => 1/d)) standardG :=
    (integrable_const _).indicator measurableSet_Ioi
  have he : rampSlope d =ᵐ[standardG.restrict (Ioi z)]
      fun x => 1/d - (Ioi d).indicator (fun _ => 1/d) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (normal_avoid d)] with x hx hn
    have hx' := hz.trans (le_of_lt hx)
    rcases lt_or_gt_of_ne hn with hl|hr
    · simp [rampSlope,abs_of_nonneg hx',hl,not_lt.mpr hl.le]
    · simp [rampSlope,abs_of_nonneg hx',hr,not_lt.mpr hr.le]
  rw [rampSlopeTail,integral_congr_ae he,integral_sub (integrable_const _) hi.integrableOn,
    setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,real_tail,real_tail,sub_zero,sub_zero]
  ring

end
end V8.RealModel
