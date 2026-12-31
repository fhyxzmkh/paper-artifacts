import V8Math.SteinShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t a : ℝ}

def rampMajorant (t d x : ℝ) :=
  (|x|+1)*(2*(exp (x-t*millBeta d)+exp (-(x-t*millBeta d))))

theorem ramp_exp_lp (ht : |t| ≤ 0.012) (d b c : ℝ) :
    MemLp (fun x => exp (b*x+c)) 2 (millSignal t d) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  apply (mill_signed_band ht d).integrable (by linarith)
  have he (x : ℝ) : exp (b*x+c)^2 = exp (2*c)*exp ((2*b)*x) := by
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

theorem rampMajorant_int (ht : |t| ≤ 0.012) (d : ℝ) :
    Integrable (rampMajorant t d) (millSignal t d) := by
  let _ := (mill_signed_band ht d).1
  have hp : MemLp (fun x => exp (x-t*millBeta d)) 2 (millSignal t d) := by
    simpa only [one_mul,sub_eq_add_neg] using ramp_exp_lp ht d 1 (-(t*millBeta d))
  have hn : MemLp (fun x => exp (-(x-t*millBeta d))) 2 (millSignal t d) := by
    simpa only [neg_one_mul,neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using ramp_exp_lp ht d (-1) (t*millBeta d)
  exact ((mill_signed_lp ht d).abs.add (memLp_const 1)).integrable_mul
    ((hp.add hn).const_mul _)

theorem ramp_normal_shift (ha : |a| ≤ 1) (x : ℝ) :
    phi (x-a)/phi x ≤ exp x+exp (-x) := by
  have he : phi (x-a) = exp (a*x-a^2/2)*phi x := by
    rw [phi_eq,phi_eq,mul_left_comm,← Real.exp_add]
    congr 2
    ring
  rw [he,mul_div_cancel_right₀ _ (phi_pos _).ne']
  have hh := mul_le_mul_of_nonneg_right ha (abs_nonneg x)
  rw [← abs_mul,one_mul] at hh
  have hb := (le_abs_self _).trans hh
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at hb
    exact (exp_le_exp.mpr (by linarith [sq_nonneg a] : a*x-a^2/2 ≤ x)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  rw [abs_of_nonpos hx] at hb
  exact (exp_le_exp.mpr (by linarith [sq_nonneg a] : a*x-a^2/2 ≤ -x)).trans
    (le_add_of_nonneg_left (exp_pos _).le)

theorem ramp_majorant (ht : |t| ≤ 0.012) (ha : |a| ≤ 1) (d x : ℝ) :
    |(x-a)*rampShift t d a x| ≤ rampMajorant t d x := by
  have hr : 0 < rampShift t d a x := div_pos (rampPDF_pos ht _ _) (rampPDF_pos ht _ _)
  rw [abs_mul,abs_of_pos hr,rampMajorant]
  apply mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl ha)) _ hr.le (by positivity)
  rw [rampShift,rampPDF,rampPDF,mul_div_mul_comm,sub_right_comm x a,mul_comm]
  have hw : rampWeight t d (x-t*millBeta d-a)/rampWeight t d (x-t*millBeta d) ≤ 2 := by
    rw [div_le_iff₀ (rampWeight_pos ht _ _)]
    linarith only [(rampWeight_range ht d (x-t*millBeta d-a)).2,(rampWeight_range ht d (x-t*millBeta d)).1]
  exact mul_le_mul hw (ramp_normal_shift ha _) (div_nonneg (phi_pos _).le (phi_pos _).le) (by norm_num)

end
end V8.RealModel
