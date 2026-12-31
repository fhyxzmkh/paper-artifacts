import V8Math.GainShiftModels
import V8Math.GainExponential
import V8Math.GainMoment

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainT_square_sum : (∫ p, gainT p^2*groupSum p ∂groupG) = 0 := by
  have hm : Measurable groupSum := by unfold groupSum;fun_prop
  apply groupOdd_integral (f := fun p => gainT p^2*groupSum p)
    ((gainT_meas.pow_const 2).mul hm)
  intro p
  simp only [gainT_odd,neg_sq,groupSum,Prod.fst_neg,Prod.snd_neg]
  ring

theorem raw_square_first : (∫ x, rawSignScore x^2*x ∂standardG) = 0 := by
  apply integral_odd_standardG (f := fun x => rawSignScore x^2*x)
    ((rawSignScore_meas.pow_const 2).mul measurable_id')
  intro x
  rw [raw_score_odd,neg_sq,mul_neg]

theorem gain_small_group {t : ℝ} (ht : |t| ≤ 1) :
    |∫ p, gainT (translateTriple t p) ∂groupG| ≤ 5*t^2 ∧
    (∫ p, gainT (translateTriple t p)^2 ∂groupG) ≤ gainInfo+10*t^2 := by
  have h := gain_group_shift t
  have h1 := h.test gainT_meas gainT_four.second gainT_sum
  have h2 := h.test (gainT_meas.pow_const (2:ℕ)) gainT_four.square gainT_square_sum
  rw [gainT_mean,sub_zero,gainT_second] at h1
  simp only [gainT_second,← pow_mul,show (2:ℕ)*2=4 from rfl] at h2
  constructor
  · exact h1.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith [gainInfo_bounds.2]⟩) |>.trans
      (gain_exp_group ht))
  · have hu := mul_le_mul (show √(∫ p, gainT p^4 ∂groupG) ≤ 2 from
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [gainT_fourth]⟩)
      (gain_exp_group ht) (Real.sqrt_nonneg _) (by norm_num)
    linarith only [(abs_le.mp (h2.trans hu)).2]

theorem gain_small_single {t : ℝ} (ht : |t| ≤ 1) :
    |∫ x, rawSignScore (x+t) ∂standardG| ≤ t^2 ∧
    (∫ x, rawSignScore (x+t)^2 ∂standardG) ≤ signVariance+t^2 := by
  have h := gain_normal_shift t
  have hz : (∫ x, rawSignScore x*x ∂standardG) = 0 := by
    simp_rw [mul_comm (rawSignScore _),rawSignScore_centered]
  have h1 := h.test rawSignScore_meas rawSignScore_lp hz
  have h2 := h.test (rawSignScore_meas.pow_const (2:ℕ)) raw_score_fourLp.square raw_square_first
  rw [rawSignScore_mean,sub_zero,raw_score_second] at h1
  simp only [raw_score_second,← pow_mul,show (2:ℕ)*2=4 from rfl,raw_score_fourth] at h2
  constructor
  · exact h1.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (Real.sqrt_le_iff.mpr ⟨zero_le_one,by unfold signVariance;nlinarith⟩)).trans
      (gain_exp_single ht))
  · have hu := mul_le_of_le_one_left (Real.sqrt_nonneg (Real.exp (1*t^2)-1-1*t^2))
      (show √rawScoreFourth ≤ 1 from Real.sqrt_le_iff.mpr
        ⟨zero_le_one,by linarith [raw_fourth_bounds.1]⟩)
    linarith only [(abs_le.mp (h2.trans (hu.trans (gain_exp_single ht)))).2]

end
end V8.RealModel
