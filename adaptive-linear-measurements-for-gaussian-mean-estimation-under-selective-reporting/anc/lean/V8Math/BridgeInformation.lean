import V8Math.BridgeSplit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

variable {b} {l a : ℝ} (hs : b.Safe l)
include hs

theorem Safe.score_upper (ha : |a| ≤ 1) (j : ℕ) :
    (∫ x in Ioi b.t, b.score a x^j*b.pdf a x) = b.D j a := by
  rw [b.std_moment]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have H := (mem_Ioi.mp hx).le
  dsimp only
  rw [hs.score_right ha H,pdf,rel,b.weight_right a H,factor]
  ring

theorem Safe.score_split (ha : |a| ≤ 1) :
    (∫ x, b.score a x^2 ∂b.law a) =
      (∫ x in Icc (-b.t) b.t, b.score a x^2*b.pdf a x) + b.evenD 2 a := by
  rw [hs.energy ha (b.score_meas a) (hs.score_lp ha),hs.score_upper ha,evenD]
  simp_rw [b.score_neg,b.pdf_neg,neg_sq,hs.score_upper (a := -a) (by rwa [abs_neg])]

theorem Safe.info_low (ha : |a| ≤ 1) :
    2*b.D 2 0 ≤ ∫ x, b.score a x^2 ∂b.law a := by
  rw [hs.score_split ha]
  apply (b.evenD_low 2 a).trans
  exact le_add_of_nonneg_left (integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (hs.pdf_pos ha x).le)

theorem Safe.score_central (ha : |a| ≤ 1) {x : ℝ} (hx : |x| ≤ b.t) :
    b.score a x^2*b.pdf a x ≤
      b.c/l * (((b.dMax + b.kMax* |x|)*b.tent x)^2*phi x) := by
  have hd := b.kp_bounds ha
  have hh : |b.dp a-b.kp a*x| ≤ b.dMax+b.kMax* |x| := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (b.kMin_nonneg.trans hd.1)]
    exact add_le_add (b.dp_bound ha) (mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _))
  have hk : |b.change a x| ≤ (b.dMax+b.kMax* |x|)*b.tent x := by
    rw [b.change_inside a hx,abs_mul,abs_of_nonneg (b.tent_ge _)]
    exact mul_le_mul_of_nonneg_right hh (b.tent_ge x)
  have hw := hs.positive ha x
  have he : b.score a x^2*b.pdf a x = b.c/b.weight a x*(|b.change a x|^2*phi x) := by
    rw [score,pdf,rel,sq_abs]
    field_simp
  rw [he]
  exact mul_le_mul (div_le_div_of_nonneg_left b.cp.le hs.pos (hs.floor a ha x hx))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hk 2) (phi_pos _).le)
    (mul_nonneg (sq_nonneg _) (phi_pos _).le) (div_nonneg b.cp.le hs.pos.le)

end TailBridge

end
end V8.RealModel
