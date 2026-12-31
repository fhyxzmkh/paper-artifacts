import V8Math.BridgeWide
import V8Math.BridgeRecurrence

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

theorem D0 : b.D 0 1 ≤ 2*b.c*phi b.t/b.t := by
  have he := b.D0_upper (show 0 < b.t-1*b.h by linarith [w.shift])
  rw [one_mul] at he
  have hh := b.tp
  apply he.trans
  apply (div_le_div_of_nonneg_left (mul_nonneg b.cp.le (phi_pos _).le)
    (by positivity : 0 < b.t/2) w.half).trans_eq
  ring

theorem D1 : b.D 1 1 ≤ 4*b.c*b.h*phi b.t/b.t^2 := by
  have he := b.D1_upper (show 0 < b.t-1*b.h by linarith [w.shift])
  rw [one_mul] at he
  have hh := b.tp
  have hl : 0 < b.t/2 := by positivity
  apply he.trans
  apply (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg b.cp.le b.hp.le) (phi_pos _).le)
    (pow_pos hl 2) (pow_le_pow_left₀ hl.le w.half 2)).trans_eq
  rw [div_pow]
  ring

theorem D2 : b.D 2 1 ≤ 16*b.c*b.h^2*phi b.t/b.t^3 := by
  have he := b.D2_upper (show 0 < b.t-1*b.h by linarith [w.shift])
  rw [one_mul] at he
  have hh := b.tp
  have hl : 0 < b.t/2 := by positivity
  apply he.trans
  have hc := b.cp
  have hf := phi_pos b.t
  apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*b.c*b.h^2*phi b.t)
    (pow_pos hl 3) (pow_le_pow_left₀ hl.le w.half 3)).trans_eq
  rw [div_pow]
  ring

theorem ratio_cube : (b.t/(b.t-b.h))^3 ≤ 1+14/b.t^2 := by
  have hp := b.tp
  have hv : b.t/(b.t-b.h) ≤ 1+2/b.t^2 := by
    rw [show b.t/(b.t-b.h) = 1+b.h/(b.t-b.h) by
      have := w.shift
      field_simp
      ring]
    apply add_le_add le_rfl
    exact (div_le_div₀ (by positivity) w.h_le (by positivity : 0 < b.t/2) w.half).trans_eq
      (by ring)
  have hl := sub_pos.mpr w.shift
  apply (pow_le_pow_left₀ (by positivity) hv 3).trans
  have hq : 2/b.t^2 ≤ 1 := by rw [div_le_one (by positivity)];nlinarith [w.big]
  have h (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : (1+y)^3 ≤ 1+7*y := by
    have h₂ := mul_le_of_le_one_right h0 h1
    have h₃ := mul_le_of_le_one_right (mul_nonneg h0 h0) h1
    linarith
  exact (h _ (by positivity) hq).trans_eq (by ring)

theorem D2_sharp : b.D 2 1 ≤ 2*b.c*b.h^2*phi b.t/b.t^3*(1+14/b.t^2) := by
  have he := b.D2_upper (show 0 < b.t-1*b.h by linarith [w.shift])
  rw [one_mul] at he
  have hc := b.cp
  have hf := phi_pos b.t
  have hh := b.tp
  apply he.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left w.ratio_cube
    (by positivity : 0 ≤ 2*b.c*b.h^2*phi b.t/b.t^3))
  rw [div_pow]
  have := sub_pos.mpr w.shift
  exact le_of_eq (by field_simp)

end Wide

end TailBridge

end
end V8.RealModel
