import V8Math.GainInfluence

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainCorr_lower {z y : ℝ} (hz : 0 < z) (hy : y ≠ 0) :
    (Iio (0:ℝ)).indicator (fun _ => -(√2*capBiasUnit*z)) y ≤ gainCorr (z,y) := by
  have hb := biasUnit_pos
  have hs : signStep z = 1 := by simp [signStep,hz]
  unfold gainCorr gainGate
  rw [hs]
  rcases lt_or_gt_of_ne hy with h|h
  · have hm : gainU (z,y) ≤ z/√2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hn : oddGaussianTail (gainU (z,y)) ≤ capBiasUnit*(z/√2) :=
      (oddGaussianTail_strictMono.monotone hm).trans (oddGaussianTail_bounds (by positivity)).2
    have he : 2*(capBiasUnit*(z/√2)) = √2*capBiasUnit*z := by
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [indicator_of_mem (mem_Iio.mpr h),signStep,ite_eq_right h.not_gt,ite_eq_left h]
    split
    · rw [zero_mul];exact neg_nonpos.mpr (by positivity)
    · linarith
  · rw [indicator_of_notMem (show y ∉ Iio (0:ℝ) from not_lt.mpr h.le),
      signStep,ite_eq_left h]
    have := (abs_le.mp (oddGaussianTail_bound (gainU (z,y)))).2
    split <;> linarith

theorem gainF_floor {z : ℝ} (hz : 0 < z) : -(3-capBiasUnit) ≤ gainF z := by
  have hi : Integrable (fun y => gainCorr (z,y)) standardG :=
    (gainCorr_bound.comp (fun y => (z,y))).integrable
      (gainCorr_meas.comp (measurable_const.prodMk measurable_id'))
  have h := integral_mono_ae ((integrable_const _).indicator measurableSet_Iio) hi
    ((normal_avoid 0).mono (fun _ hy => gainCorr_lower hz hy))
  have ht := standardG_tail_symmetry 0
  rw [neg_zero] at ht
  rw [integral_indicator_const _ measurableSet_Iio,smul_eq_mul,standardG_lt,neg_zero,
    show Q 0 = 1/2 by linarith] at h
  rw [gainF_formula,rawSignScore,signStep,ite_eq_left hz]
  have hb : √2 ≤ 3-capBiasUnit := by
    have hs : √(2:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith [biasUnit_bounds.2.2.2]
  linarith only [h,mul_le_mul_of_nonneg_right hb (mul_nonneg biasUnit_pos.le hz.le)]

end
end V8.RealModel
