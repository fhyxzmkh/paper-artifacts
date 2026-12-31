import V8Math.PrivateLower

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem LargeLog.mills_floor {n : ℕ} {L x : ℝ} (h : LargeLog n L) (hx : 1 ≤ x) (hu : x ≤ L) :
    0.39*Real.exp (L^2/2-x^2/2)/(2*L) ≤ n*Q x := by
  have hp := h.pos
  have hh : 0 < x := by linarith
  have hr : 1/(2*L) ≤ x/(x^2+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu hh.le]
  have hs : 0.39 ≤ stdPeak := by linarith [peak_interval.1]
  have he := mul_le_mul (mul_le_mul_of_nonneg_right hs (Real.exp_pos (-x^2/2)).le)
    hr (by positivity) (mul_nonneg (by linarith : 0 ≤ stdPeak) (Real.exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mills_lower x) h.npos.le)
  rw [phi_eq,h.size]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [Real.exp_sub,neg_div,Real.exp_neg]
  exact le_of_eq (by ring)

namespace PrivateBit

def penalty (L : ℝ) := (2*Real.log L+14)/L
def threshold (L : ℝ) := L-1-penalty L

variable {n : ℕ} {L : ℝ}

theorem penalty_range (h : LargeLog n L) : penalty L ∈ Icc (0:ℝ) 0.01 :=
  ⟨div_nonneg (by linarith [h.log_high]) h.pos.le,
    (div_le_iff₀ h.pos).mpr (by linarith [h.log_low,h.big])⟩

theorem exp_thirteen : 1000 ≤ Real.exp 13 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show 2 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 10
  rw [← Real.exp_natCast_mul] at he
  exact (show (1000:ℝ) ≤ 2^10 by norm_num).trans (he.trans (Real.exp_le_exp.mpr (by norm_num)))

theorem threshold_mass (h : LargeLog n L) :
    100*L ≤ n*Q (threshold L+1) := by
  obtain ⟨ha,hb⟩ := penalty_range h
  have hp := h.pos
  have hv : threshold L+1 = L-penalty L := by unfold threshold;ring
  rw [hv]
  have hk : (2:ℕ)*Real.log L+13 ≤ L^2/2-(L-penalty L)^2/2 := by
    have hh : penalty L*L = 2*Real.log L+14 := div_mul_cancel₀ _ hp.ne'
    push_cast
    nlinarith
  have he := Real.exp_le_exp.mpr hk
  rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_log hp] at he
  have ht := (mul_le_mul_of_nonneg_left exp_thirteen (sq_nonneg L)).trans he
  apply le_trans _ (h.mills_floor (by linarith [h.big] : 1 ≤ L-penalty L) (by linarith))
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem threshold_high (h : LargeLog n L) : Real.exp (L/2) ≤ n*Q (threshold L) := by
  have hh := score_secant (threshold L) (show (-1:ℝ) ≤ 0 by norm_num)
  simp only [score,sub_zero,sub_neg_eq_add] at hh
  have hs : L/2 ≤ threshold L+1/2 := by
    unfold threshold
    linarith [h.big,(penalty_range h).2]
  have he : L/2+Real.log (Q (threshold L+1)) ≤ Real.log (Q (threshold L)) := by linarith
  have ht := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_log (Q_pos _),Real.exp_log (Q_pos _)] at ht
  have hv : 1 ≤ n*Q (threshold L+1) := by linarith [threshold_mass h,h.big]
  have hi := mul_le_mul_of_nonneg_left ht h.npos.le
  linarith only [hi,mul_le_mul_of_nonneg_left hv (Real.exp_pos (L/2)).le]

theorem threshold_square (h : LargeLog n L) : L^2 ≤ n*Q (threshold L) := by
  apply le_trans _ (threshold_high h)
  have h₁ := Real.exp_le_exp.mpr (show (2:ℕ)*Real.log L ≤ L/2 by
    push_cast
    linarith [h.log_low,h.big])
  rwa [Real.exp_natCast_mul,Real.exp_log h.pos] at h₁

end PrivateBit

end
end V8.RealModel
