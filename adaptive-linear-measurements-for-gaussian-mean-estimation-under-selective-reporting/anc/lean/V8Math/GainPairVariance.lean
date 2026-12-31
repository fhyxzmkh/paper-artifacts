import V8Math.GainConditional

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem hidden_signs (v : ℝ) : ∀ᵐ x ∂standardG, signPairSum v x =
    if |x| < |v| then 2*signStep v else 0 := by
  filter_upwards [normal_avoid v,normal_avoid (-v)] with x hx hy
  unfold signPairSum signStep
  rcases le_total 0 v with h|h
  · simp only [abs_of_nonneg h,abs_lt]
    split_ifs <;> grind
  · simp only [abs_of_nonpos h,abs_lt]
    split_ifs <;> grind

theorem hidden_hit (v : ℝ) : standardG.real {x | |x| < |v|} = |oddGaussianTail v| := by
  by_cases hv : v = 0
  · subst v
    have he : {x : ℝ | |x| < 0} = ∅ := by ext x;simp [not_lt.mpr (abs_nonneg x)]
    simp [oddGaussianTail_zero,he,Measure.real_def]
  have he : (fun x => signPairSum v x^2) =ᵐ[standardG]
      {x : ℝ | |x| < |v|}.indicator (fun _ => (4:ℝ)) := by
    filter_upwards [hidden_signs v] with x hx
    by_cases h : |x| < |v| <;> simp [hx,h,indicator,mul_pow,signStep_sq hv]
    norm_num
  have hm : MeasurableSet {x : ℝ | |x| < |v|} :=
    measurableSet_lt continuous_id.abs.measurable measurable_const
  have h := integral_congr_ae he
  rw [integral_indicator_const _ hm,signPairSum_sq,smul_eq_mul] at h
  linarith

theorem gainH_mean (v : ℝ) : (∫ x, gainH v x ∂standardG) = gainMean v := by
  simp_rw [gainH_eq]
  rw [integral_sub (integrable_const _) ((signPairSum_lp v).integrable (by norm_num)),
    signPairSum_mean,integral_const,probReal_univ,one_smul,gainMean]

theorem gainH_second (v : ℝ) :
    (∫ x, gainH v x^2 ∂standardG) = gainMean v^2+splitGain v := by
  have he (x) : gainH v x^2 = (signPairSum v x-√2*capBiasUnit*v)^2 := by
    rw [gainH_eq]
    ring
  simp_rw [he]
  rw [mean_sq_center (signPairSum_lp v),signPairSum_mean,signPairSum_sq,gainMean,splitGain]
  linarith only [sq_abs (oddGaussianTail v)]

theorem gainH_variance (v : ℝ) :
    (∫ x, (gainH v x-gainMean v)^2 ∂standardG) = splitGain v := by
  rw [mean_sq_center (gainH_four v).second,gainH_second,gainH_mean]
  ring

end
end V8.RealModel
