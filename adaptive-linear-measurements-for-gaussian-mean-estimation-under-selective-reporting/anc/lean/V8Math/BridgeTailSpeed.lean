import V8Math.BridgeCut

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem speed_cut (a : ℝ) {x : ℝ} (hx : b.t ≤ x) :
    b.speed a x = ((b.front x hx).D 1 a+b.excess x*(b.front x hx).D 0 a)/(b.c*phi x) := by
  rw [speed,b.flux_cut a hx,pdf,rel,b.weight_right a hx]
  have := b.cp
  have := phi_pos x
  field_simp

theorem speed_tail_ge (a : ℝ) {x : ℝ} (hx : b.t ≤ x) : 0 ≤ b.speed a x := by
  rw [b.speed_cut a hx]
  exact div_nonneg (add_nonneg ((b.front x hx).D_nonneg _ _) (mul_nonneg
    (mul_nonneg b.hp.le (sub_nonneg.mpr hx)) ((b.front x hx).D_nonneg _ _)))
    (mul_nonneg b.cp.le (phi_pos x).le)

theorem speed_tail_mono {x : ℝ} (hx : b.t ≤ x) :
    Monotone (fun a => b.speed a x) := by
  intro a d had
  simp only [b.speed_cut _ hx]
  exact div_le_div_of_nonneg_right
    (add_le_add ((b.front x hx).D_mono _ had) (mul_le_mul_of_nonneg_left
      ((b.front x hx).D_mono _ had) (mul_nonneg b.hp.le (sub_nonneg.mpr hx))))
    (mul_nonneg b.cp.le (phi_pos x).le)

theorem tilt_pdf (a x : ℝ) :
    exp (-(a*b.h)*x+(a*b.h)^2/2)*phi (x-a*b.h) = phi x := by
  rw [phi_eq,phi_eq,mul_left_comm,← exp_add]
  congr 2
  ring

theorem D_ratio (a : ℝ) :
    b.D 0 a / (b.c*phi b.t) = Q (b.t-a*b.h) / phi (b.t-a*b.h) := by
  rw [b.D_zero]
  have hp := phi_pos b.t
  have hq := phi_pos (b.t-a*b.h)
  have hc := b.cp
  rw [div_eq_div_iff (mul_pos hc hp).ne' hq.ne']
  linear_combination b.c * Q (b.t-a*b.h) * b.tilt_pdf a b.t

theorem speed_Q (a : ℝ) {x : ℝ} (hx : b.t ≤ x) :
    b.speed a x = b.h*(1-(b.t-a*b.h)*(Q (x-a*b.h)/phi (x-a*b.h))) := by
  have he : (b.front x hx).D 0 a / (b.c*phi x) = Q (x-a*b.h)/phi (x-a*b.h) :=
    (b.front x hx).D_ratio a
  rw [b.speed_cut a hx,(b.front x hx).D_first,← he]
  change (b.h*(b.c*phi x-(x-a*b.h)*(b.front x hx).D 0 a) +
    b.h*(x-b.t)*(b.front x hx).D 0 a)/(b.c*phi x) = _
  have hc := b.cp
  have hp := phi_pos x
  field_simp
  ring

theorem speed_limit_tail (ht : b.h ≤ b.t) {a x : ℝ} (ha : a ≤ 1) (hx : b.t ≤ x) :
    b.speed a x ≤ b.h := by
  rw [b.speed_Q a hx]
  apply mul_le_of_le_one_right b.hp.le
  apply sub_le_self
  exact mul_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_left b.hp.le ha).trans ht))
    (div_nonneg (Q_pos _).le (phi_pos _).le)

end TailBridge

end
end V8.RealModel
