import V8Math.BridgeBulk
import V8Math.EdgeRadius
import V8Math.GaussianPolynomial

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

structure Wide (ε : ℝ) : Prop where
  sel : ε ∈ Ioc (0:ℝ) (1/2)
  cal : b.Calibrated ε
  big : 128 ≤ b.t

def base (ε : ℝ) := √(1-ε^2)

theorem center_exp {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/2)) :
    exp (center ε) = base ε := by
  have hp : 0 < 1-ε^2 := by nlinarith [he.1,he.2]
  unfold base
  have hh : log (exp (center ε)) = log (√(1-ε^2)) := by
    rw [log_exp,log_sqrt hp.le]
    rfl
  exact Real.log_injOn_pos (exp_pos _) (sqrt_pos.mpr hp) hh

theorem bell_six {t : ℝ} (ht : 128 ≤ t) : phi t*t^6 ≤ 1 := by
  have hp : 0 < t := by linarith
  have hh : phi t ≤ exp (-(t^2/2)) := by
    rw [phi_eq,neg_div]
    exact mul_le_of_le_one_left (exp_pos _).le
      (show stdPeak ≤ 1 by linarith [peak_interval.2])
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ t^6)).trans
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  apply le_trans _ (pow_div_factorial_le_exp _ (by positivity : (0:ℝ) ≤ t^2/2) 4)
  norm_num [Nat.factorial]
  have hl : 384 ≤ t^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg hp.le 6)]

namespace Wide
variable {b} {ε : ℝ} (w : b.Wide ε)
include w

theorem amp : b.h*b.t ≤ 0.55 := by
  rw [w.cal.width]
  exact (radius_bounds w.sel.1 w.sel.2).2

theorem h_le : b.h ≤ 1/b.t :=
  (le_div_iff₀ b.tp).mpr (by linarith [w.amp])

theorem h_one : b.h ≤ 1 :=
  w.h_le.trans ((div_le_one b.tp).mpr (by linarith [w.big]))

theorem shift : b.h < b.t := by linarith [w.h_one,w.big]

theorem half : b.t/2 ≤ b.t-b.h := by linarith [w.h_one,w.big]

theorem c_le : b.c ≤ base ε := by
  rw [w.cal.scale,← center_exp w.sel]
  exact exp_le_exp.mpr (sub_le_self _ (by positivity))

theorem c_one : b.c ≤ 1 := w.c_le.trans (Real.sqrt_le_one.mpr (by nlinarith))

theorem deficit : 1-b.c ≤ 0.51*(b.h*b.t)^2 := by
  have hc := log_le_log (cosh_pos (radius ε)) (cosh_le_exp_half_sq (radius ε))
  rw [radius_cosh w.sel,log_exp,← w.cal.width] at hc
  have hh : 100*b.h^2 ≤ (b.h*b.t)^2 := by
    rw [mul_pow,mul_comm (100:ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [w.big]) (sq_nonneg _)
  rw [w.cal.scale]
  linarith only [hc,hh,sq_nonneg b.h,add_one_le_exp (center ε-b.h^2/2)]

theorem c_low : 0.84 ≤ b.c := by
  have h := pow_le_pow_left₀ (mul_pos b.hp b.tp).le w.amp 2
  linarith only [w.deficit,h]

theorem bulk0 : 0.8 ≤ b.B 0 := by
  apply le_trans _ b.B0_bounds.1
  have hl : 0.98 ≤ 1-1/b.t := by
    rw [le_sub_comm,div_le_iff₀ b.tp]
    linarith [w.big]
  exact le_trans (by norm_num : (0.8:ℝ) ≤ 0.84*0.98)
    (mul_le_mul w.c_low hl (by norm_num) b.cp.le)

theorem bulk2 : 0.8 ≤ b.B 2 := by
  apply le_trans _ b.B2_bounds.1
  have hl : 0.98 ≤ 1-2/b.t := by
    rw [le_sub_comm,div_le_iff₀ b.tp]
    linarith [w.big]
  exact le_trans (by norm_num : (0.8:ℝ) ≤ 0.84*0.98)
    (mul_le_mul w.c_low hl (by norm_num) b.cp.le)

end Wide

end TailBridge

end
end V8.RealModel
