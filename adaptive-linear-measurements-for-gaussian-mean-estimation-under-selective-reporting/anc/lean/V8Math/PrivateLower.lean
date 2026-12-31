import V8Math.ReciprocalShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit
variable {n : ℕ} {L : ℝ}

theorem rare_guard (h : LargeLog n L) :
    leading L-241/L^4 ≤ Encoder.rareLoss n (delta L) (bN n L) := by
  have hp := h.pos
  have hh : (delta L/2)^2 ≤ 1 := by
    obtain ⟨ha,hb⟩ := delta_small h
    nlinarith
  have hs : 1/L^6 ≤ 1/L^4 := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    exact pow_le_pow_right₀ (by linarith [h.big]) (by decide)
  have he := mul_le_mul_of_nonneg_left ((moderate_small h).trans hs) (sq_nonneg (delta L/2))
  have hk := he.trans (mul_le_of_le_one_left (by positivity) hh)
  unfold Encoder.rareLoss
  rw [show 241/L^4 = 240/L^4 + 1/L^4 by ring]
  linarith only [hk,target_shift h]

theorem lower (h : LargeLog n L) :
    leading L-241/L^4 ≤ privateRisk n (1/2) := by
  apply Encoder.reduce_rare (delta_small h) (bN_range h) (rare_guard h)
  intro f hr hs
  have hp := h.pos
  exact (small_guarantee h hr hs).mono
    ((sub_le_self _ (by positivity)).trans (small_shift h))

end PrivateBit

end
end V8.RealModel
