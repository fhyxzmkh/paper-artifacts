import V8Math.BridgeScale

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

namespace Wide
variable {b} {ε : ℝ} (w : b.Wide ε)
include w

theorem jump_le : b.jump ≤ 5*b.h*phi b.t/b.t^2 := by
  have h1 : b.D 1 1 ≤ 4*b.h*phi b.t/b.t^2 := by
    apply w.D1.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (phi_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) w.c_one) b.hp.le
  apply (add_le_add h1 ((mul_le_of_le_one_left b.dMax_nonneg w.c_one).trans w.shortD)).trans_eq
  ring

theorem slope_sq : b.slopeBudget^2 ≤ 49*b.remainder := by
  have h := (mul_le_of_le_one_left b.kMax_nonneg w.c_one).trans w.smallK
  apply (pow_le_pow_left₀ b.slopeBudget_nonneg h 2).trans
  convert w.scale_bound 7 using 1
  norm_num

theorem jump_sq : b.jump^2*(2/(b.t*phi b.t)) ≤ 50*b.remainder := by
  have ht := b.tp
  have hf := phi_pos b.t
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.jump_nonneg w.jump_le 2)
    (by positivity : 0 ≤ 2/(b.t*phi b.t))).trans_eq
  unfold remainder
  field_simp
  ring

theorem central_cost : b.centralCost (3/4) ≤ 396*b.remainder := by
  have h : 2/(b.c*(3/4)) ≤ 4 := by
    rw [div_le_iff₀ (by have := b.cp; positivity)]
    linarith [w.c_low]
  have he := add_le_add w.jump_sq w.slope_sq
  have hp := phi_pos b.t
  have ht := b.tp
  rw [centralCost,show 2*b.jump^2/(b.c*(3/4))*(2/(b.t*phi b.t))+
    2*b.slopeBudget^2/(b.c*(3/4)) =
      2/(b.c*(3/4))*(b.jump^2*(2/(b.t*phi b.t))+b.slopeBudget^2) by ring]
  exact (mul_le_mul h he (by positivity) (by norm_num)).trans_eq (by ring)

theorem tail_cost : b.tailCost 1 ≤ 192*b.remainder := by
  have ht := b.tp
  have hp := phi_pos b.t
  have hh := b.hp
  have hl : 0 < b.t/2 := by positivity
  have hd := pow_le_pow_left₀ hl.le w.half 2
  have he : b.D 2 1 ≤ 16*b.h^2*phi b.t/b.t^3 := by
    apply w.D2.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) w.c_one) (sq_nonneg _)
  have h0 : b.D 0 1 ≤ 2*phi b.t/b.t := by
    apply w.D0.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) w.c_one) hp.le) ht.le
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (sq_pos_of_pos hl) hd
  have h2 := div_le_div_of_nonneg_left hh.le (sq_pos_of_pos hl) hd
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg hh.le (sq_nonneg _)) h2 2) (by norm_num : (0:ℝ) ≤ 2)
  apply (add_le_add (mul_le_mul h1 he (b.D_nonneg _ _) (by positivity))
    (mul_le_mul h3 h0 (b.D_nonneg _ _) (by positivity))).trans_eq
  unfold remainder
  field_simp
  ring

end Wide

end TailBridge

end
end V8.RealModel
