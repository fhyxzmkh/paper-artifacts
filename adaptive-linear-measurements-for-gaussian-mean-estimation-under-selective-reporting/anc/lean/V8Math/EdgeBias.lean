import V8Math.EdgePair

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

theorem small_gaussian : 2^43*phi p.B ≤ p.B := by
  have hb := p.bp
  have hc : 0 < stdPeak := by linarith [peak_interval.1]
  have hl : log stdPeak ≤ 0 := Real.log_nonpos hc.le (by linarith [peak_interval.2])
  have hr : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp := phi_pos p.B
  rw [← log_le_log_iff (by positivity) hb,log_mul (by norm_num) hp.ne',
    log_pow,p.log_phi]
  norm_num
  nlinarith [p.big,log_nonneg (show 1 ≤ p.B by linarith [p.big])]

theorem β_small : |p.β| ≤ p.ε/p.B^3 := by
  have hb := p.bp
  have he := p.ep
  have hh := (le_add_of_nonneg_right (integral_nonneg
    (μ := p.ref) (f := fun x => p.Δ x^2) (fun _ => sq_nonneg _))).trans p.energy_bound
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply hh.trans
  field_simp
  exact p.small_gaussian

theorem target_difference : |p.h-p.β-p.a/p.B| ≤ 17*p.ε/p.B^3 := by
  have hb := p.bp
  have he := p.ep
  have heq : p.h-p.β-p.a/p.B = -(8*p.a/p.B^3)-p.β := by rw [h];ring
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_of_pos (div_pos (by linarith [p.ap]) (pow_pos hb 3))]
  apply (add_le_add le_rfl p.β_small).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [p.ae]) (by positivity)

theorem shrink : 0 ≤ 1-√(1-p.s^2) ∧ 1-√(1-p.s^2) ≤ 1/p.B^2 := by
  have he : 0 ≤ 1-p.s^2 := by nlinarith [p.s_mem.1,p.s_mem.2]
  have hu : √(1-p.s^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hh := sq_sqrt he
  have hs : p.s^2 = 1/p.B^2 := by rw [s,div_pow,one_pow]
  exact ⟨sub_nonneg.mpr hu,by nlinarith [sqrt_nonneg (1-p.s^2)]⟩

theorem location_close : |p.u-p.a/p.B| ≤ 19*p.ε/p.B^3 := by
  let c := √(1-p.s^2)
  have hc : 0 ≤ c := sqrt_nonneg _
  have hd : c ≤ 1 := by unfold c;linarith [p.shrink.1]
  have he : p.u-p.a/p.B = c*(p.h-p.β-p.a/p.B)-(1-c)*(p.a/p.B) := by
    unfold u c
    ring
  have hu := mul_le_mul p.shrink.2 (div_le_div_of_nonneg_right p.ae p.bp.le)
    (div_pos p.ap p.bp).le (by positivity)
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hc,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hd) (div_pos p.ap p.bp).le)]
  apply (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hd).trans p.target_difference) hu).trans_eq
  ring

end Edge

end
end V8.RealModel
