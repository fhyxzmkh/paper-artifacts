import V8Math.BridgeBand

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def cap (a : ℝ) := 1+b.h+|b.d a|+b.t * |b.k a|+|b.dp a|+b.t * |b.kp a|

theorem cap_cont : Continuous b.cap := by
  have hd : Continuous b.d := continuous_iff_continuousAt.mpr fun a =>
    (b.d_deriv a).continuousAt
  have hk : Continuous b.k := continuous_iff_continuousAt.mpr fun a =>
    (b.k_deriv a).continuousAt
  have he : Continuous (b.evenD 0) := continuous_iff_continuousAt.mpr fun a =>
    (b.evenD_deriv 0 a).continuousAt
  have ho : Continuous (b.oddD 1) := continuous_iff_continuousAt.mpr fun a =>
    (b.oddD_deriv 1 a).continuousAt
  unfold cap dp kp
  fun_prop

theorem cap_ge (a : ℝ) : 1+b.h ≤ b.cap a := by
  unfold cap
  have h1 := mul_nonneg b.tp.le (abs_nonneg (b.k a))
  have h2 := mul_nonneg b.tp.le (abs_nonneg (b.kp a))
  linarith only [h1,h2,abs_nonneg (b.d a),abs_nonneg (b.dp a)]

theorem cap_pos (a : ℝ) : 0 < b.cap a :=
  (add_pos zero_lt_one b.hp).trans_le (b.cap_ge a)

theorem cap_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, |a| ≤ 2 → b.cap a ≤ K := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    b.cap_cont.continuousOn
  refine ⟨|C|,abs_nonneg _,fun a ha => ?_⟩
  have h := hC a (abs_le.mp ha)
  rw [Real.norm_of_nonneg (b.cap_pos a).le] at h
  exact h.trans (le_abs_self C)

theorem cap_even (a : ℝ) : b.cap (-a) = b.cap a := by
  simp [cap,b.d_neg,b.k_neg,b.dp_neg,b.kp_neg]

theorem adjust_bound (p q : ℝ) {x : ℝ} (hx : |x| ≤ b.t) :
    |(p-q*x)*b.tent x| ≤ |p|+b.t * |q| := by
  rw [abs_mul,abs_of_nonneg (b.tent_ge x)]
  apply (mul_le_of_le_one_right (abs_nonneg _) (b.tent_le _)).trans
  apply (abs_sub _ _).trans
  rw [abs_mul,mul_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (abs_nonneg _))

theorem pair_center_bound (a : ℝ) {x : ℝ} (hx : |x| ≤ b.t) :
    |b.weight a x| + |b.change a x| ≤ b.cap a := by
  rw [b.weight_inside a hx,b.change_inside a hx]
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl
    (b.adjust_bound (b.d a) (b.k a) hx))) (b.adjust_bound (b.dp a) (b.kp a) hx)).trans
  rw [abs_one,cap]
  linarith only [b.hp]

end TailBridge

end
end V8.RealModel
