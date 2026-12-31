import V8Math.BridgeSafe

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

variable {b} {l a : ℝ}

theorem Safe.positive (hs : b.Safe l) (ha : |a| ≤ 1) (x : ℝ) : 0 < b.weight a x := by
  rcases le_total x (-b.t) with h|h
  · rw [b.weight_left a h]
    exact exp_pos _
  rcases le_total b.t x with g|g
  · rw [b.weight_right a g]
    exact exp_pos _
  exact hs.pos.trans_le (hs.floor a ha x (abs_le.mpr ⟨h,g⟩))

theorem log_estimate {w u : ℝ} (hl : 0 < l) (hu : l ≤ 1)
    (hw : l ≤ w) (he : |w-1| ≤ l*u) : |log w| ≤ u := by
  have hp := hl.trans_le hw
  have h := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans he) hl
  rw [abs_le] at he ⊢
  constructor
  · have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at hx
    have he' : w⁻¹ ≤ u+1 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith only [he.1,mul_le_mul_of_nonneg_right hw h]
    linarith
  · have h1 := mul_le_of_le_one_left h hu
    linarith only [Real.log_le_sub_one_of_pos hp,he.2,h1]

theorem Safe.central_log (hs : b.Safe l) (ha : |a| ≤ 1) {x : ℝ} (hx : |x| ≤ b.t) :
    |log (b.weight a x)| ≤ b.h*(b.t-|x|) := by
  apply log_estimate hs.pos hs.le_one (hs.floor a ha x hx)
  apply (b.center_size a hx).trans
  apply (mul_le_mul_of_nonneg_right (hs.slope a ha) (b.tent_ge x)).trans
  rw [b.tent_inside hx]
  apply le_of_eq
  have := b.tp
  field_simp

theorem Safe.log_band (hs : b.Safe l) (ha : |a| ≤ 1) (x : ℝ) :
    |log (b.weight a x)-a*b.h*x| ≤ b.h*b.t := by
  have hh : |a*b.h*b.t| ≤ b.h*b.t := by
    rw [abs_mul,abs_mul,abs_of_pos b.hp,abs_of_pos b.tp]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left b.hp.le ha) b.tp.le
  rcases le_total x (-b.t) with h|h
  · rw [b.weight_left a h,log_exp,excess,show -a*(b.h*(-x-b.t))-a*b.h*x = a*b.h*b.t by ring]
    exact hh
  rcases le_total b.t x with g|g
  · rw [b.weight_right a g,log_exp,excess,show a*(b.h*(x-b.t))-a*b.h*x = -(a*b.h*b.t) by ring,abs_neg]
    exact hh
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos b.hp]
  have he := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left b.hp.le ha) (abs_nonneg x)
  linarith only [he,hs.central_log ha (abs_le.mpr ⟨h,g⟩)]

end TailBridge

end
end V8.RealModel
