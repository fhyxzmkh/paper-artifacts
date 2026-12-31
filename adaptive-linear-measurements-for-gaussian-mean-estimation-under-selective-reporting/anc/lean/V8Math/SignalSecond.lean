import V8Math.OddTailBounds

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem shiftLikelihood_integral (a : ℝ) {f : ℝ → ℝ} (hm : Measurable f) :
    (∫ y, shiftLikelihood a y * f y ∂standardG) = ∫ z, f (z+a) ∂standardG := by
  have h : standardG.map (fun z => z+a) = gaussianReal a 1 := by
    rw [standardG,gaussianReal_map_add_const,zero_add]
  rw [← integral_map (φ := fun z : ℝ => z+a) (by fun_prop) hm.aestronglyMeasurable,
    h,gaussian_shift_density,integral_withDensity_eq_integral_toReal_smul
      (shiftLikelihood_meas _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e (y : ℝ) : (ENNReal.ofReal (shiftLikelihood a y)).toReal = shiftLikelihood a y :=
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  simp only [e,smul_eq_mul]

theorem signalLikelihood_mass {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, signalLikelihood t y ∂standardG) = 1 := by
  let _ := (signSignal_inBand ht le_rfl).1
  have h : signSignal t Set.univ = 1 := measure_univ
  rw [signSignal_density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((signalLikelihood_lp t).integrable (by norm_num))
      (ae_of_all _ (signalLikelihood_nonneg ht))] at h
  have he := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (integral_nonneg (signalLikelihood_nonneg ht)),
    ENNReal.toReal_one] at he

theorem normal_sign_mean (u : ℝ) :
    (∫ z, signStep (u+z) ∂standardG) = oddGaussianTail u := by
  simpa using shifted_sign_expectation u (show (0:ℝ)<1 by norm_num)

theorem normal_sign_int (u : ℝ) :
    Integrable (fun z => signStep (u+z)) standardG := by
  simpa using shifted_sign_integrable u 1

theorem signWeight_second (t u : ℝ) :
    (∫ z, signWeight t (u+z)^2 ∂standardG) =
      1+t^2-2*t*oddGaussianTail u := by
  have e : (fun z => signWeight t (u+z)^2) =ᵐ[standardG]
      fun z => (1+t^2) - (2*t)*signStep (u+z) := by
    filter_upwards [normal_avoid (-u)] with z hz
    have h := signStep_sq (show u+z ≠ 0 by intro h; apply hz; linarith)
    unfold signWeight
    linear_combination t^2*h
  rw [integral_congr_ae e,integral_sub (integrable_const _) ((normal_sign_int u).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,normal_sign_mean]

theorem signalLikelihood_second (t : ℝ) :
    (∫ y, signalLikelihood t y ^ 2 ∂standardG) =
      Real.exp ((t*capBiasUnit)^2)*(1+t^2-2*t*oddGaussianTail (t*capBiasUnit)) := by
  let u := t*capBiasUnit
  let f := fun y => signWeight t (y-u)^2
  have hf : Measurable f :=
    ((signWeight_meas t).comp (measurable_id.sub_const u)).pow_const _
  have e (y : ℝ) : signalLikelihood t y ^ 2 =
      Real.exp (u^2)*(shiftLikelihood (2*u) y*f y) := by
    change (shiftLikelihood u y * signWeight t (y-u))^2 = _
    rw [mul_pow,← mul_assoc,shiftLikelihood,shiftLikelihood,sq (Real.exp _),
      ← Real.exp_add,← Real.exp_add]
    have he : u*y-u^2/2+(u*y-u^2/2) = u^2+(2*u*y-(2*u)^2/2) := by ring
    rw [he]
  simp_rw [e]
  rw [integral_const_mul,shiftLikelihood_integral _ hf]
  have he (z : ℝ) : f (z+2*u) = signWeight t (u+z)^2 := by
    unfold f
    rw [show z+2*u-u = u+z by ring]
  simp_rw [he,signWeight_second]
  rfl

end
end V8.RealModel
