import V8Math.EdgeDisplacement

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def far (y : ℝ) := p.B*(|y|-2*p.B)

theorem far_scale {y : ℝ} (hy : 2*p.B ≤ |y|) :
    y^4 ≤ (2*p.B)^4*exp (p.far y) := by
  have h : 0 < 2*p.B := by linarith [p.bp]
  have he : |y| ≤ 2*p.B*exp (p.far y/4) := by
    have hh : |y|-2*p.B ≤ p.far y/4 := by
      unfold far
      nlinarith [p.big]
    have hm := Real.add_one_le_exp (p.far y/4)
    nlinarith [p.big]
  have hu := pow_le_pow_left₀ (abs_nonneg y) he 4
  rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ y^4),mul_pow,
    show (exp (p.far y/4))^4 = exp (p.far y) by
      rw [← Real.exp_natCast_mul];push_cast;ring_nf] at hu
  exact hu

theorem far_density (y : ℝ) :
    p.g y ≤ 3 * phi (2*p.B) * exp (-(2*p.far y)) := by
  have hc : 0 < stdPeak := by linarith [peak_interval.1]
  have he : log (phi (2*p.B)) = log stdPeak-(2*p.B)^2/2 := by
    rw [show phi (2*p.B) = stdPeak*exp (-(2*p.B)^2/2) from phi_eq _,
      log_mul hc.ne' (exp_pos _).ne',log_exp]
    ring
  rw [← log_le_log_iff (p.gp _) (mul_pos (mul_pos (by norm_num) (phi_pos _)) (exp_pos _)),
    log_mul (mul_pos (by norm_num) (phi_pos _)).ne' (exp_pos _).ne',
    log_mul (by norm_num) (phi_pos _).ne',log_exp,p.log_g,he,p.variance_term]
  have hn : 0 ≤ p.d/(2*p.v) := div_nonneg p.dp.le (by linarith [p.vp])
  unfold far
  linarith [mul_nonneg hn (sq_nonneg y),p.logv.1,p.dt,p.tu,Real.log_three_gt_d9,
    sq_abs y,sq_nonneg (|y|-2*p.B)]

theorem far_weight (y ε : ℝ) {z : ℝ} (hz : |z| ≤ 2*ε*|y|) (hy : 2*p.B ≤ |y|) :
    z^2*(y^2/p.B^2)*p.g y ≤ 192*ε^2*p.B^2*phi (2*p.B) * exp (-|p.far y|) := by
  have hb := p.bp
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  have ht : z^2*y^2 ≤ (2*ε)^2*((2*p.B)^4*exp (p.far y)) := by
    apply (mul_le_mul_of_nonneg_right hh (sq_nonneg y)).trans
    rw [mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (p.far_scale hy) (sq_nonneg _)
  rw [← mul_div_assoc,abs_of_nonneg (show 0 ≤ p.far y from mul_nonneg hb.le (sub_nonneg.mpr hy))]
  apply (mul_le_mul (div_le_div_of_nonneg_right ht (sq_nonneg _)) (p.far_density y)
    (p.gp y).le (by positivity)).trans_eq
  rw [show exp (-p.far y) = exp (p.far y)*exp (-(2*p.far y)) by
    rw [← exp_add];congr 1;ring]
  field_simp
  ring

end Edge

end
end V8.RealModel
