import V8Math.EdgeFar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def extra (x : ℝ) := if |x| ≤ 2*p.B then 0 else p.Δ x^2*(x^2/p.B^2)
def cost (x : ℝ) := p.Δ x^2*(1+x^2/p.B^2)

theorem extra_meas : Measurable p.extra := by
  have hm := p.Δ_cont.measurable
  unfold extra
  refine Measurable.ite (measurableSet_le continuous_id.abs.measurable measurable_const)
    measurable_const ?_
  fun_prop

theorem extra_nn (x : ℝ) : 0 ≤ p.extra x := by unfold extra;split <;> positivity

theorem extra_point (x : ℝ) : |p.extra x*p.g x| ≤
    192*p.ε^2*p.B^2*phi (2*p.B) * exp (-p.B*|(|x|-2*p.B)|) := by
  have hu := phi_pos (2*p.B)
  rw [abs_of_nonneg (mul_nonneg (p.extra_nn _) (p.gp _).le)]
  unfold extra
  split
  · rw [zero_mul]
    positivity
  · rename_i hh
    have hx := le_of_not_ge hh
    have hz : |p.Δ x| ≤ 2*p.ε*|x| :=
      (p.point_bound x).trans (by nlinarith [p.big,p.ep])
    have he := p.far_weight x p.ε hz hx
    rw [far,abs_mul,abs_of_pos p.bp] at he
    rw [neg_mul]
    exact he

theorem extra_moment : Integrable p.extra p.ref ∧
    (∫ x, p.extra x ∂p.ref) ≤ 768*p.ε^2*p.B*phi (2*p.B) := by
  have hu := phi_pos (2*p.B)
  have hm : Measurable (fun x => p.extra x*p.g x) := p.extra_meas.mul p.gc.measurable
  obtain ⟨hi,hh⟩ := rayKernel_bound p.bp (2*p.B)
    (show 0 ≤ 192*p.ε^2*p.B^2*phi (2*p.B) by positivity) hm p.extra_point
  constructor
  · rw [ref,gaussianReal_of_var_ne_zero _ p.νp.ne',
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [toReal_gaussianPDF]
    exact hi
  · have he : (∫ x, p.extra x ∂p.ref) = ∫ x, p.extra x*p.g x := by
      rw [ref,integral_gaussianReal_eq_integral_smul p.νp.ne']
      exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    rw [he]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans (hh.trans_eq ?_))
    have hb := p.bp
    field_simp
    ring

theorem far_vanish : p.B^9 * phi (2*p.B) ≤ phi p.B := by
  have hb := p.bp
  have ht := phi_pos (2*p.B)
  have hc : 0 < stdPeak := by linarith [peak_interval.1]
  have he : log (phi (2*p.B)) = log stdPeak-(2*p.B)^2/2 := by
    rw [show phi (2*p.B) = stdPeak*exp (-(2*p.B)^2/2) from phi_eq _,
      log_mul hc.ne' (exp_pos _).ne',log_exp]
    ring
  rw [← log_le_log_iff (by positivity) (phi_pos _),log_mul (pow_pos hb _).ne' ht.ne',
    log_pow,p.log_phi,he]
  norm_num
  nlinarith [log_le_sub_one_of_pos hb,p.big]

end Edge

end
end V8.RealModel
