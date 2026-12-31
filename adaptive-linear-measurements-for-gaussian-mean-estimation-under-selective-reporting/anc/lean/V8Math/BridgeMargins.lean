import V8Math.BridgeWideSlope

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

theorem tiny {j : ℕ} (hj : j ≤ 6) : phi b.t*b.t^j ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [w.big] : 1 ≤ b.t) hj)
    (phi_pos _).le).trans (bell_six w.big)

theorem small_phi : phi b.t ≤ 1/128 := by
  have h := w.tiny (by decide : 1 ≤ (6:ℕ))
  rw [pow_one] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left w.big (phi_pos b.t).le]

omit w in
theorem d_origin : b.d 0 = (1-b.c)/b.B 0 := by
  rw [d,evenD,neg_zero,b.D_origin]
  ring

theorem d_one : |b.d 1| ≤ 0.64*(b.h*b.t)^2+b.dMax := by
  have he := b.d_bounds (show |(0:ℝ)| ≤ 1 by norm_num)
  have hd : b.d 0 ≤ 0.64*(b.h*b.t)^2 := by
    rw [d_origin,div_le_iff₀ (b.B_pos _)]
    linarith only [w.deficit,mul_le_mul_of_nonneg_left w.bulk0 (sq_nonneg (b.h*b.t)),
      sq_nonneg (b.h*b.t)]
  have hn : 0 ≤ b.d 0 := by
    rw [d_origin]
    exact div_nonneg (sub_nonneg.mpr w.c_one) (b.B_pos _).le
  rw [abs_le]
  constructor <;> linarith [b.dMax_nonneg,sq_nonneg (b.h*b.t)]

theorem correction : 2*b.dMax+b.t*b.k 1 ≤ 0.01*(b.h*b.t) := by
  have ht := b.tp
  have hh := b.hp
  have hf := phi_pos b.t
  have h1 : b.dMax ≤ b.h*phi b.t := w.shortD.trans (div_le_self
    (by positivity) (by nlinarith [w.big]))
  have h2 : b.t*b.k 1 ≤ 7*b.h*phi b.t := by
    apply (mul_le_mul_of_nonneg_left (at_one_k.trans w.smallK) ht.le).trans_eq
    field_simp
  linarith only [h1,h2,mul_le_mul_of_nonneg_left w.small_phi hh.le,
    mul_le_mul_of_nonneg_left w.big hh.le,hh]

theorem amplitude : |b.d 1|+b.dMax+b.t*b.k 1 ≤ 0.4*(b.h*b.t) := by
  have hp := mul_pos b.hp b.tp
  linarith only [w.d_one,w.correction,mul_le_mul_of_nonneg_left w.amp hp.le,hp]

theorem safe : b.Safe (3/4) := by
  have hp := mul_pos b.hp b.tp
  apply b.safe_of_bound (by norm_num) (by norm_num)
  · linarith only [w.amplitude,w.amp]
  · linarith only [w.amplitude,hp]

end Wide

end TailBridge

end
end V8.RealModel
