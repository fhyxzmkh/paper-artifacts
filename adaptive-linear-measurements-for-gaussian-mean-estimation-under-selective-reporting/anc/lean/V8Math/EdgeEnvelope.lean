import V8Math.EdgeGaussian

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

variable {y : ℝ}

theorem tail_max (hy : p.B ≤ |y|) :
    (max (p.q y) (p.g y))^2 ≤ 25*(phi p.B * exp (-p.r y/2))*p.g y := by
  have h := p.gp y
  have ht := phi_pos p.B
  rcases le_total (p.q y) (p.g y) with ha|ha
  · rw [max_eq_right ha,sq]
    apply mul_le_mul_of_nonneg_right _ h.le
    apply (p.tail_g hy).trans
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) ht.le)
      (exp_le_exp.mpr (by linarith [p.rp hy])) (exp_pos _).le (by positivity)
  · rw [max_eq_left ha]
    have hu := (p.q_band y).2.trans
      (mul_le_mul_of_nonneg_right (by linarith [p.eu] : 1+p.ε ≤ 1.5) (p.basep y).le)
    have hb := (div_le_iff₀ h).mp (p.tail_base hy)
    apply (pow_le_pow_left₀ (p.qp _).le hu 2).trans
    rw [mul_pow]
    linarith [mul_nonneg (mul_nonneg ht.le (exp_pos (-p.r y/2)).le) h.le]

theorem ray_power (hy : p.B ≤ |y|) :
    p.r y+p.r y^2 ≤ 256 * exp (p.r y/8) := by
  have h := Real.add_one_le_exp (p.r y/16)
  have hm : 1+p.r y ≤ 16*exp (p.r y/16) := by linarith
  rw [show p.r y/8 = p.r y/16+p.r y/16 by ring,exp_add]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ 1+p.r y by linarith [p.rp hy]) hm 2,p.rp hy]

theorem err_ratio (hy : p.B ≤ |y|) :
    p.err y ^ 2 / p.g y ≤ (4096*p.t)^2 * phi p.B * exp (-p.r y/4) := by
  have h := abs_log_gap (p.qp y) (p.gp y)
  have hm : 0 ≤ max (p.q y) (p.g y) := (p.qp y).le.trans (le_max_left _ _)
  have hl := h.trans (mul_le_mul_of_nonneg_left ((p.ray_log hy).trans
    (mul_le_mul_of_nonneg_left (p.ray_power hy) (by linarith [p.tp]))) hm)
  have hs := sq_le_sq.mpr (hl.trans (le_abs_self _))
  rw [mul_pow] at hs
  rw [div_le_iff₀ (p.gp y)]
  apply (hs.trans (mul_le_mul_of_nonneg_right (p.tail_max hy) (sq_nonneg _))).trans
  have he : exp (-p.r y/2) * (exp (p.r y/8))^2 = exp (-p.r y/4) := by
    rw [sq,← exp_add,← exp_add]
    congr 1
    ring
  rw [← he]
  have hc := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg p.t)
    (phi_pos p.B).le) (exp_pos (-p.r y/2)).le) (sq_nonneg (exp (p.r y/8)))) (p.gp y).le
  linarith only [hc]

theorem err_tail (hy : p.B ≤ |y|) :
    |p.err y| ≤ 8192*p.t*phi p.B * exp (-p.r y/2) := by
  have hp := p.tp
  have ht := phi_pos p.B
  have h := (div_le_iff₀ (p.gp y)).mp (p.err_ratio hy)
  have hd := exp_le_exp.mpr (show -p.r y/4 ≤ 0 by linarith [p.rp hy])
  rw [exp_zero] at hd
  have hu := (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ (4096*p.t)^2 * phi p.B by positivity))
  rw [mul_one] at hu
  have ha := h.trans (mul_le_mul hu (p.tail_g hy) (p.gp _).le (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq (exp _),← exp_add,show -p.r y/2 + -p.r y/2 = -p.r y by ring]
  linarith [show 0 ≤ p.t^2*phi p.B^2*exp (-p.r y) by positivity]

end Edge

end
end V8.RealModel
