import V8Math.RampPDF
import V8Math.GainPairVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem rampSlope_meas (d : ℝ) : Measurable (rampSlope d) :=
  Measurable.ite (measurableSet_lt continuous_id'.abs.measurable measurable_const)
    measurable_const measurable_const

theorem rampScore_meas (t d : ℝ) : Measurable (rampScore t d) := by
  have hm : Measurable (rampWeight t d) := by rw [rampWeight_eq];exact (millTilt_shape d).weightMeas t
  unfold rampScore
  have hs := rampSlope_meas d
  fun_prop

variable {d t : ℝ}

theorem rampSlope_bound (hd : 0 < d) (x : ℝ) : |rampSlope d x| ≤ 1/d := by
  unfold rampSlope
  split
  · exact (abs_of_pos (by positivity)).le
  · rw [abs_zero];positivity

theorem rampSlope_uniform (hd : 0 < d) : UniformBound (rampSlope d) :=
  ⟨_,by exact one_div_nonneg.mpr hd.le,rampSlope_bound hd⟩

theorem rampSlope_mean (hd : 0 < d) :
    (∫ z, rampSlope d z ∂standardG) = millBeta d := by
  have hh := hidden_hit d
  rw [abs_of_pos hd,abs_of_nonneg (oddGaussianTail_nonneg hd.le)] at hh
  have he : rampSlope d = {z : ℝ | |z| < d}.indicator (fun _ => 1/d) := by
    ext z
    simp [rampSlope,Set.indicator]
  rw [he,integral_indicator (measurableSet_lt continuous_id'.abs.measurable measurable_const),
    setIntegral_const,smul_eq_mul,hh,← ramp_first hd]
  field_simp

theorem rampSlope_second (hd : 0 < d) :
    (∫ z, rampSlope d z^2 ∂standardG) = millBeta d/d := by
  have he (z : ℝ) : rampSlope d z^2 = rampSlope d z/d := by
    unfold rampSlope
    split <;> ring
  simp_rw [he,integral_div,rampSlope_mean hd]

theorem rampScore_weight (ht : |t| ≤ 0.012) (d z : ℝ) :
    (rampScore t d (z+t*millBeta d)-t*millBeta d)*rampWeight t d z =
      -t*rampSlope d z := by
  rw [rampScore,add_sub_cancel_right,sub_right_comm,sub_self,zero_sub,
    neg_mul,div_mul_cancel₀ _ (rampWeight_pos ht _ _).ne',neg_mul]

theorem rampScore_bound (ht : |t| ≤ 0.012) (hd : 0 < d) :
    UniformBound (rampScore t d) := by
  refine ⟨|t*millBeta d| + (0.012*(1/d))/0.988,by positivity,fun x => ?_⟩
  unfold rampScore
  apply (abs_sub _ _).trans
  rw [abs_div,abs_mul t (rampSlope _ _),abs_of_pos (rampWeight_pos ht _ _)]
  exact add_le_add le_rfl (div_le_div₀ (by positivity) (mul_le_mul ht
    (rampSlope_bound hd _) (abs_nonneg _) (by norm_num)) (by norm_num) (rampWeight_range ht _ _).1)

end
end V8.RealModel
