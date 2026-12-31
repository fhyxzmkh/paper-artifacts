import V8Math.BridgeWideTail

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

theorem smallD : b.dMax ≤ 40*b.h^2*phi b.t/b.t^3 := by
  have he : b.oddD 1 1 ≤ 2*(16*1*b.h^2*phi b.t/b.t^3) := by
    have hf := phi_pos b.t
    have ht := b.tp
    apply (b.oddD_gap 1).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply w.D2.trans
    gcongr
    exact w.c_one
  apply (div_le_div₀ (by have := b.tp;have := phi_pos b.t;positivity) he
    (by norm_num : (0:ℝ) < 0.8) w.bulk0).trans_eq
  ring

theorem shortD : b.dMax ≤ b.h*phi b.t/b.t^2 := by
  have ht := b.tp
  have hf := phi_pos b.t
  have hh := b.hp
  apply w.smallD.trans
  field_simp
  linarith [w.h_one,w.big]

theorem thinD : b.D 1 1 ≤ phi b.t/b.t := by
  have ht := b.tp
  have hf := phi_pos b.t
  apply w.D1.trans
  field_simp
  linarith only [(mul_le_of_le_one_left b.hp.le w.c_one).trans w.h_one,w.big]

theorem mass_high : b.evenD 0 1 ≤ 4*phi b.t/b.t := by
  have ht := b.tp
  have hf := phi_pos b.t
  have h : b.D 0 1 ≤ 2*phi b.t/b.t := by
    apply w.D0.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) w.c_one) hf.le) ht.le
  unfold evenD
  rw [show 4*phi b.t/b.t = 2*(2*phi b.t/b.t) by ring]
  linarith only [h,b.D_mono 0 (by norm_num : (-1:ℝ) ≤ 1)]

theorem smallK : b.kMax ≤ 7*b.h*phi b.t/b.t := by
  have ht := b.tp
  have hf := phi_pos b.t
  have hh := b.hp
  have h₁ : b.oddD 1 1 ≤ phi b.t/b.t :=
    (sub_le_self _ (b.D_nonneg _ _)).trans w.thinD
  have he := mul_le_mul_of_nonneg_left (add_le_add w.mass_high h₁) hh.le
  apply (div_le_div₀ (by positivity) he (by norm_num : (0:ℝ) < 0.8) w.bulk2).trans
  field_simp
  norm_num

omit w in
theorem at_one_k : b.k 1 ≤ b.kMax := by
  have hp : 0 ≤ b.h*b.oddD 1 1/b.B 2 :=
    div_nonneg (mul_nonneg b.hp.le (b.oddD_ge _ zero_le_one)) (b.B_pos _).le
  exact sub_nonneg.mp (b.kMax_gap.symm ▸ hp : 0 ≤ b.kMax - b.k 1)

end Wide

end TailBridge

end
end V8.RealModel
