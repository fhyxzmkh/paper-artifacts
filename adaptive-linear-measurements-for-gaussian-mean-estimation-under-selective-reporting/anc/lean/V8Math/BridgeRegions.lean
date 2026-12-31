import V8Math.BridgeWeight

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem shift_below (a : ℝ) {x : ℝ} (hx : x ≤ b.t) : b.tailShift a x = 0 := by
  simp [tailShift,slice,not_lt.mpr hx]

theorem shift_above (a : ℝ) {x : ℝ} (hx : b.t ≤ x) :
    b.tailShift a x = exp (a*b.excess x)-1 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [b.shift_below a le_rfl]
    simp [excess]
  simp [tailShift,slice,h,factor,sub_eq_add_neg]

theorem weight_inside (a : ℝ) {x : ℝ} (hx : |x| ≤ b.t) :
    b.weight a x = 1+(b.d a-b.k a*x)*b.tent x := by
  rw [weight,b.shift_below _ (abs_le.mp hx).2,b.shift_below _ (neg_le.mp (abs_le.mp hx).1)]
  simp [adjust]

theorem weight_right (a : ℝ) {x : ℝ} (hx : b.t ≤ x) :
    b.weight a x = exp (a*b.excess x) := by
  have h := b.tp.trans_le hx
  rw [weight,b.shift_above a hx,b.shift_below _ (by linarith [b.tp]),adjust,
    b.tent_outside (hx.trans (le_abs_self _))]
  ring

theorem weight_left (a : ℝ) {x : ℝ} (hx : x ≤ -b.t) :
    b.weight a x = exp (-a*b.excess (-x)) := by
  rw [← b.weight_right (-a) (le_neg.mpr hx),b.weight_neg,neg_neg]

theorem change_inside (a : ℝ) {x : ℝ} (hx : |x| ≤ b.t) :
    b.change a x = (b.dp a-b.kp a*x)*b.tent x := by
  simp [change,slice,adjust,not_lt.mpr (abs_le.mp hx).2,not_lt.mpr (neg_le.mp (abs_le.mp hx).1)]

theorem change_right (a : ℝ) {x : ℝ} (hx : b.t ≤ x) :
    b.change a x = b.excess x*b.weight a x := by
  have h := b.tp.trans_le hx
  rcases hx.eq_or_lt with e|e
  · subst x
    rw [b.change_inside a (by rw [abs_of_pos b.tp]),b.tent_outside (le_abs_self _)]
    simp [excess]
  rw [b.weight_right a hx,change,adjust,b.tent_outside (hx.trans (le_abs_self _))]
  simp [slice,factor,e,not_lt.mpr (show -x ≤ b.t by linarith [b.tp])]

end TailBridge

end
end V8.RealModel
