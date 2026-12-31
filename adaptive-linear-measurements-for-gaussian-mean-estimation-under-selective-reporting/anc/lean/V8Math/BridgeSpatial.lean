import V8Math.BridgeJoins
import V8Math.BridgeMotion

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem core_slope_bound (a u x : ℝ) (hu : |u| = 1) (hx : u*x ∈ Icc 0 b.t) :
    |b.coreSlope a u x| ≤ b.amplitude a/b.t := by
  have hl : |1-2*u*x/b.t| ≤ 1 := by
    have h : 0 ≤ 2*u*x/b.t := div_nonneg (by linarith [hx.1]) b.tp.le
    have g : 2*u*x/b.t ≤ 2 := (div_le_iff₀ b.tp).mpr (by linarith [hx.2])
    rw [abs_le]
    constructor <;> linarith
  apply (abs_sub _ _).trans
  rw [abs_div,abs_mul,abs_neg,hu,one_mul,abs_of_pos b.tp,abs_mul,amplitude,add_div,
    mul_div_cancel_left₀ _ b.tp.ne']
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hl)

theorem slope_core (a : ℝ) {x : ℝ} (hl : -b.t ≤ x) (hu : x < b.t) :
    |b.slope a x| ≤ b.amplitude a/b.t := by
  rw [slope,ite_eq_right (not_lt.mpr hl),ite_eq_left hu]
  split_ifs with h
  · exact b.core_slope_bound _ _ _ (by norm_num) (by constructor <;> linarith)
  exact b.core_slope_bound _ _ _ (by norm_num) (by constructor <;> linarith)

theorem slope_tail (a : ℝ) {x : ℝ} (hx : x < -b.t ∨ b.t ≤ x) :
    b.slope a x = a*b.h*b.weight a x := by
  rcases hx with h|h
  · rw [slope,ite_eq_left h]
  have hp := b.tp
  simp [slope,not_lt.mpr h,show ¬ x < -b.t by linarith,show ¬ x < 0 by linarith]

variable {b} {a l : ℝ}

theorem Safe.space_bound (hs : b.Safe l) (ha : |a| ≤ 1) (x : ℝ) :
    |b.space a x+x| ≤ b.h := by
  rw [space,sub_add_cancel,abs_div,abs_of_pos (hs.positive ha x)]
  rcases em (x < -b.t ∨ b.t ≤ x) with h|h
  · rw [b.slope_tail a h,abs_mul,abs_of_pos (hs.positive ha x),mul_div_cancel_right₀ _
      (hs.positive ha x).ne',abs_mul,abs_of_pos b.hp]
    exact mul_le_of_le_one_left b.hp.le ha
  push Not at h
  rw [div_le_iff₀ (hs.positive ha x)]
  apply (b.slope_core a h.1 h.2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.floor a ha x (abs_le.mpr ⟨h.1,h.2.le⟩)) b.hp.le)
  rw [div_le_iff₀ b.tp,mul_comm b.h]
  exact hs.slope a ha

theorem Safe.space_abs (hs : b.Safe l) (ha : |a| ≤ 1) (x : ℝ) :
    |b.space a x| ≤ |x|+b.h := by
  have := abs_sub_abs_le_abs_sub (b.space a x) (-x)
  rw [sub_neg_eq_add,abs_neg] at this
  linarith [hs.space_bound ha x]

end TailBridge

end
end V8.RealModel
