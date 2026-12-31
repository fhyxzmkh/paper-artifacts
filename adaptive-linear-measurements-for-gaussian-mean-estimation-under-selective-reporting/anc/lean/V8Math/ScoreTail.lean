import V8Math.GaussianRemainder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def oddGaussianTail (x : ℝ) := Q (-x) - Q x

theorem oddGaussianTail_meas : Measurable oddGaussianTail :=
  (Q_anti.antitone.measurable.comp measurable_neg).sub Q_anti.antitone.measurable

theorem standardG_lt (x : ℝ) : standardG.real (Iio x) = Q (-x) := by
  have hm : standardG.map (fun y => -y) = standardG := by
    simp [standardG,gaussianReal_map_neg]
  have he : (fun y : ℝ => -y) ⁻¹' Ioi (-x) = Iio x := by
    ext y
    simp
  calc
    _ = (standardG.map (fun y => -y)).real (Ioi (-x)) := by
      rw [Measure.real_def,Measure.real_def,Measure.map_apply
        (show Measurable (fun y : ℝ => -y) from measurable_neg) measurableSet_Ioi,he]
    _ = _ := by rw [hm,real_tail,sub_zero]

theorem shifted_sign_integrable (a b : ℝ) :
    Integrable (fun y => signStep (a+b*y)) standardG := by
  apply Integrable.of_bound (signStep_meas.comp (by fun_prop :
    Measurable (fun y : ℝ => a+b*y))).aestronglyMeasurable 1
  exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact signStep_bound _

theorem shifted_sign_expectation (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ y, signStep (a+b*y) ∂standardG) = oddGaussianTail (a/b) := by
  have h (y : ℝ) : signStep (a+b*y) =
      (Ioi (-(a/b))).indicator (fun _ => (1:ℝ)) y -
      (Iio (-(a/b))).indicator (fun _ => (1:ℝ)) y := by
    have hp : y ∈ Ioi (-(a/b)) ↔ 0 < a+b*y := by
      rw [mem_Ioi,← neg_div,div_lt_iff₀ hb]
      constructor <;> intro <;> linarith
    have hn : y ∈ Iio (-(a/b)) ↔ a+b*y < 0 := by
      rw [mem_Iio,← neg_div,lt_div_iff₀ hb]
      constructor <;> intro <;> linarith
    simp only [signStep,Set.indicator,hp,hn]
    split_ifs <;> norm_num
    linarith
  simp_rw [h]
  rw [integral_sub ((integrable_const _).indicator measurableSet_Ioi)
    ((integrable_const _).indicator measurableSet_Iio),
    integral_indicator_const _ measurableSet_Ioi,integral_indicator_const _ measurableSet_Iio,
    standardG_lt,real_tail,neg_neg,sub_zero,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  rfl

def rawSignScore (x : ℝ) := capBiasUnit*x - signStep x

theorem rawSignScore_meas : Measurable rawSignScore :=
  (measurable_id.const_mul _).sub signStep_meas

theorem rawSignScore_lp : MemLp rawSignScore 2 standardG :=
  (standardG_memLp.const_mul _).sub (MemLp.of_bound signStep_meas.aestronglyMeasurable 1
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact signStep_bound _))

theorem rawSignScore_expectation (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ y, rawSignScore (a+b*y) ∂standardG) = capBiasUnit*a - oddGaussianTail (a/b) := by
  have hi := standardG_memLp.integrable (by norm_num)
  have hu : Integrable (fun y => a+b*y) standardG :=
    (integrable_const _).add (hi.const_mul _)
  unfold rawSignScore
  rw [integral_sub (hu.const_mul _) (shifted_sign_integrable a b),integral_const_mul,
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
    integral_id_gaussianReal,integral_const,probReal_univ,one_smul,mul_zero,add_zero,
    shifted_sign_expectation a hb]

end
end V8.RealModel
