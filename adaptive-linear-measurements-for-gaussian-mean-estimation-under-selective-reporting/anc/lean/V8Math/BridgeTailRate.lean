import V8Math.BridgeSplit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem speed_tail_x {a : ℝ} (ha : a ≤ 1) (ht : b.h ≤ b.t) :
    MonotoneOn (b.speed a) (Ici b.t) := by
  intro x hx y hy hxy
  rw [b.speed_Q _ (mem_Ici.mp hx),b.speed_Q _ (mem_Ici.mp hy)]
  apply mul_le_mul_of_nonneg_left _ b.hp.le
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((mul_le_of_le_one_left b.hp.le ha).trans ht))
  have hh := one_div_le_one_div_of_le (H_pos _) (H_mono (sub_le_sub_right hxy (a*b.h)))
  simpa only [H,one_div,inv_div] using hh

theorem speed_one_bound (ht : b.h < b.t) {x : ℝ} (hx : b.t ≤ x) :
    b.speed 1 x ≤ b.h*((x-b.t)/(x-b.h)+1/(x-b.h)^2) := by
  rw [b.speed_Q 1 hx,one_mul]
  have hl : 0 < x-b.h := sub_pos.mpr (ht.trans_le hx)
  have hm : (x-b.h)/((x-b.h)^2+1) ≤ Q (x-b.h)/phi (x-b.h) := by
    rw [le_div_iff₀ (phi_pos _),mul_comm]
    exact mills_lower _
  apply mul_le_mul_of_nonneg_left _ b.hp.le
  apply (sub_le_sub_left (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht.le)) 1).trans
  calc
    _ = ((x-b.t)*(x-b.h)+1)/((x-b.h)^2+1) := by field_simp;ring
    _ ≤ ((x-b.t)*(x-b.h)+1)/(x-b.h)^2 := by
      exact div_le_div_of_nonneg_left
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hx) hl.le) zero_le_one)
        (sq_pos_of_pos hl) (le_add_of_nonneg_right zero_le_one)
    _ = _ := by field_simp

theorem speed_tail_bound (ht : b.h < b.t) {a x : ℝ} (ha : a ≤ 1) (hx : b.t ≤ x) :
    b.speed a x ≤ b.excess x/(b.t-b.h)+b.h/(b.t-b.h)^2 := by
  apply ((b.speed_tail_mono hx ha).trans (b.speed_one_bound ht hx)).trans
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,mul_one,← excess]
  have hd := sub_pos.mpr ht
  have hl := sub_le_sub_right hx b.h
  exact add_le_add (div_le_div_of_nonneg_left (mul_nonneg b.hp.le (sub_nonneg.mpr hx)) hd hl)
    (div_le_div_of_nonneg_left b.hp.le (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hl _))

end TailBridge

end
end V8.RealModel
