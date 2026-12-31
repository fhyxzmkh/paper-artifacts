import V8Math.RampSlope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem UniformBound.two {X : Type} [MeasurableSpace X] {f : X → ℝ}
    (hf : UniformBound f) (mf : Measurable f) {P : Measure X} [IsFiniteMeasure P] :
    MemLp f 2 P :=
  (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr
    (hf.sq.integrable (mf.pow_const 2))

variable {t d : ℝ}

theorem rampScore_mean (ht : |t| ≤ 0.012) (hd : 0 < d) :
    (∫ x, rampScore t d x ∂millSignal t d) = 0 := by
  let _ := (mill_signed_band ht d).1
  have hi : Integrable (rampScore t d) (millSignal t d) :=
    (rampScore_bound ht hd).integrable (rampScore_meas t d)
  have h := mill_shift_integral ht d ((rampScore_meas t d).sub_const (t*millBeta d))
  simp only [rampScore_weight ht] at h
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul,rampSlope_mean hd] at h
  linarith

theorem rampScore_majorant (ht : |t| ≤ 0.012) (d z : ℝ) :
    (rampScore t d (z+t*millBeta d)-t*millBeta d)^2*rampWeight t d z ≤
      (0.012^2/0.988)*rampSlope d z^2 := by
  have he := rampWeight_pos ht d z
  have hh : t^2 ≤ 0.012^2 := by nlinarith [sq_abs t,abs_nonneg t]
  apply le_of_mul_le_mul_right _ he
  rw [mul_assoc,← sq,← mul_pow,rampScore_weight ht,mul_pow,neg_sq]
  have hb : t^2 ≤ 0.012^2/0.988*rampWeight t d z := by
    linarith only [(rampWeight_range ht d z).1,hh]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (rampSlope d z))]

theorem rampScore_fisher (ht : |t| ≤ 0.012) (hd : 0 < d) :
    (∫ x, rampScore t d x^2 ∂millSignal t d) ≤ millF d := by
  let _ := (mill_signed_band ht d).1
  let c := t*millBeta d
  let f := fun x => (rampScore t d x-c)^2
  have hi := rampScore_bound ht hd
  have mf : Measurable f := ((rampScore_meas t d).sub_const _).pow_const _
  have hf : UniformBound f := (hi.sub (UniformBound.const _)).sq
  have hm := (hi.two (rampScore_meas _ _) : MemLp _ 2 (millSignal t d))
  have hc := memLp_const (μ := millSignal t d) (p := 2) c
  have hh := forecast_mse hc hm
  simp only [integral_mul_const,rampScore_mean ht hd,integral_const,probReal_univ,
    one_smul,zero_mul,mul_zero,sub_zero] at hh
  apply le_trans (b := ∫ z, f z ∂millSignal t d)
  · unfold f
    rw [hh];exact le_add_of_nonneg_right (sq_nonneg _)
  rw [mill_shift_integral ht d mf]
  have hw : Measurable (rampWeight t d) := by
    rw [rampWeight_eq];exact (millTilt_shape d).weightMeas t
  have hb : UniformBound (rampWeight t d) := by
    rw [rampWeight_eq];exact (millTilt_shape d).weightBound t
  have hz := ((hf.comp (fun z => z+c)).mul hb).integrable (μ := standardG)
    ((mf.comp (measurable_id'.add_const c)).mul hw)
  have hs := ((rampSlope_uniform hd).sq.integrable (μ := standardG)
    ((rampSlope_meas d).pow_const 2)).const_mul (0.012^2/0.988)
  apply (integral_mono hz hs (rampScore_majorant ht d)).trans
  rw [integral_const_mul,rampSlope_second hd]
  calc
    _ ≤ 0.012^2/0.988*(capBiasUnit/d) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (ramp_beta_bounds hd).2 hd.le) (by norm_num)
    _ = millF d := by unfold millF; norm_num; ring

end
end V8.RealModel
