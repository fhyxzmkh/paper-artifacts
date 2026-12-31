import V8Math.EdgeRay

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

theorem log_phi : log (phi p.B) = log stdPeak-p.B^2/2 := by
  have hc : 0 < stdPeak := by linarith [peak_interval.1]
  rw [phi_eq,← show stdPeak = (√(2*π))⁻¹ from rfl,log_mul hc.ne' (exp_pos _).ne',log_exp]
  ring

theorem variance_term (y : ℝ) :
    y^2/(2*p.v) = y^2/2+p.d/(2*p.v)*y^2 := by
  have h := p.vp
  rw [show p.d = 1-p.v by rw [v];ring]
  field_simp
  ring

theorem adjustment : p.d/(2*p.v) ≤ 0.01 ∧ p.d/(2*p.v)*p.B^2 ≤ 0.4 := by
  have h := p.vp
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith [p.dt,p.tu,p.vl]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [p.db,p.au,p.vl]

theorem gB_lower : phi p.B ≤ 3*p.g p.B := by
  rw [← log_le_log_iff (phi_pos _) (mul_pos (by norm_num) (p.gp _)),
    log_mul (by norm_num) (p.gp _).ne',p.log_g,p.log_phi,p.variance_term]
  linarith [p.adjustment.2,p.logv.2,Real.log_three_gt_d9]

theorem core_inverse {y : ℝ} (hy : |y| ≤ p.B) :
    phi p.B ≤ 3*p.g y * exp (p.r y/2) := by
  have h : p.g p.B ≤ p.g y * exp (p.r y/2) := by
    rw [← log_le_log_iff (p.gp _) (mul_pos (p.gp _) (exp_pos _)),p.log_g,
      log_mul (p.gp _).ne' (exp_pos _).ne',p.log_g,log_exp,p.variance_term p.B,p.variance_term y]
    have hn : 0 ≤ p.d/(2*p.v) := div_nonneg p.dp.le (by linarith [p.vp])
    have hh : y^2 ≤ p.B^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
    unfold r
    nlinarith [mul_le_mul_of_nonneg_left hh hn,mul_le_mul_of_nonneg_left hy (abs_nonneg y),sq_abs y]
  rw [mul_assoc]
  exact p.gB_lower.trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem tail_g {y : ℝ} (hy : p.B ≤ |y|) :
    p.g y ≤ 3*phi p.B * exp (-p.r y) := by
  rw [← log_le_log_iff (p.gp _) (mul_pos (mul_pos (by norm_num) (phi_pos _)) (exp_pos _)),
    log_mul (mul_pos (by norm_num) (phi_pos _)).ne' (exp_pos _).ne',
    log_mul (by norm_num) (phi_pos _).ne',log_exp,p.log_g,p.log_phi,p.variance_term]
  have hn : 0 ≤ p.d/(2*p.v) := div_nonneg p.dp.le (by linarith [p.vp])
  linarith [mul_nonneg hn (sq_nonneg y),p.ray_lower hy,p.logv.1,p.dt,p.tu,Real.log_three_gt_d9]

theorem tail_base {y : ℝ} (hy : p.B ≤ |y|) :
    p.base y ^ 2 / p.g y ≤ 9*phi p.B * exp (-p.r y/2) := by
  have hh := p.adjustment
  have hs : p.h*y ≤ 0.55+0.01*p.r y := by
    have hm := mul_le_mul_of_nonneg_left (le_abs_self y) p.hp.le
    have ha := mul_le_mul_of_nonneg_right p.hu (sub_nonneg.mpr hy)
    have hr : |y|-p.B ≤ p.r y := le_mul_of_one_le_left (sub_nonneg.mpr hy) (by linarith [p.big])
    linarith [p.ha,p.au]
  have ht : 0 ≤ y^2-p.B^2 := by linarith [p.ray_lower hy,p.rp hy]
  rw [← log_le_log_iff (div_pos (pow_pos (p.basep _) _) (p.gp _))
      (mul_pos (mul_pos (by norm_num) (phi_pos _)) (exp_pos _)),
    log_div (pow_pos (p.basep _) _).ne' (p.gp _).ne',log_pow,p.log_base,p.log_g,p.variance_term,
    log_mul (mul_pos (by norm_num) (phi_pos _)).ne' (exp_pos _).ne',
    log_mul (by norm_num) (phi_pos _).ne',log_exp,p.log_phi,show (9:ℝ) = 3^2 by norm_num,log_pow]
  norm_num
  linarith [mul_le_mul_of_nonneg_right hh.1 ht,hh.2,p.logv.2,p.ray_lower hy,
    p.rp hy,Real.log_three_gt_d9,sq_nonneg p.h]

end Edge

end
end V8.RealModel
