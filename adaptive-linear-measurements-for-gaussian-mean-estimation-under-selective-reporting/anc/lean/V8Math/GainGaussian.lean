import V8Math.GainLargeShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gain_group_gaussian (t : ℝ) :
    |∫ p, gainT (translateTriple t p) ∂groupG| ≤ 14*t^2 ∧
    (∫ p, gainT (translateTriple t p)^2 ∂groupG) ≤ gainInfo+100*t^2 := by
  rcases le_or_gt |t| 1 with ht|ht
  · obtain ⟨h1,h2⟩ := gain_small_group ht
    constructor <;> nlinarith
  have h : |t| ≤ t^2 := by nlinarith [sq_abs t]
  constructor
  · have hi := (gain_shift_lp t).integrable (by norm_num)
    have h0 := (abs_integral_le_integral_abs).trans (gainT_translation t)
    rw [integral_sub hi gainT_four.integrable,gainT_mean,sub_zero] at h0
    linarith only [h,h0]
  · linarith only [ht,h,gain_large_group t,gainInfo_bounds.1]

theorem gain_single_gaussian (t : ℝ) :
    |∫ x, rawSignScore (x+t) ∂standardG| ≤ 2*t^2 ∧
    (∫ x, rawSignScore (x+t)^2 ∂standardG) ≤ signVariance+100*t^2 := by
  rcases le_or_gt |t| 1 with ht|ht
  · obtain ⟨h1,h2⟩ := gain_small_single ht
    constructor <;> nlinarith
  have h : |t| ≤ t^2 := by nlinarith [sq_abs t]
  constructor
  · have hi := (gain_single_lp t).integrable (by norm_num)
    have h0 := (abs_integral_le_integral_abs).trans (raw_translation t)
    rw [integral_sub hi raw_score_fourLp.integrable,rawSignScore_mean,sub_zero] at h0
    linarith only [h,h0,mul_le_mul_of_nonneg_right biasUnit_bounds.2.2.2 (abs_nonneg t)]
  · linarith only [ht,h,gain_large_single t,signVariance_lower]

end
end V8.RealModel
