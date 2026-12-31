import V8Math.BridgeBand

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def rise (x : ℝ) := max 0 (b.excess x)

theorem rise_cont : Continuous b.rise := by unfold rise excess; fun_prop

theorem rise_inside {x : ℝ} (hx : x ≤ b.t) : b.rise x = 0 :=
  max_eq_left (mul_nonpos_of_nonneg_of_nonpos b.hp.le (sub_nonpos.mpr hx))

theorem rise_above {x : ℝ} (hx : b.t ≤ x) : b.rise x = b.excess x :=
  max_eq_right (mul_nonneg b.hp.le (sub_nonneg.mpr hx))

theorem shift_eq (a x : ℝ) :
    b.tailShift a x = exp (a*b.rise x)-1 := by
  rcases le_total x b.t with h|h
  · simp [b.rise_inside h,b.shift_below a h]
  rw [b.shift_above a h,b.rise_above h]

theorem slice_one_eq (a x : ℝ) :
    b.slice 1 a x = b.rise x*exp (a*b.rise x) := by
  rcases lt_or_ge b.t x with h|h
  · simp [b.rise_above h.le,slice,factor,h]
  simp [b.rise_inside h,slice,not_lt.mpr h]

theorem weight_cont (a : ℝ) : Continuous (b.weight a) := by
  have ht := b.tent_cont
  have hr := b.rise_cont
  unfold weight adjust
  simp_rw [b.shift_eq]
  fun_prop

theorem change_cont (a : ℝ) : Continuous (b.change a) := by
  have ht := b.tent_cont
  have hr := b.rise_cont
  unfold change adjust
  simp_rw [b.slice_one_eq]
  fun_prop

theorem pdf_cont (a : ℝ) : Continuous (b.pdf a) :=
  (continuous_const.mul (b.weight_cont a)).mul phi_cont

end TailBridge

end
end V8.RealModel
