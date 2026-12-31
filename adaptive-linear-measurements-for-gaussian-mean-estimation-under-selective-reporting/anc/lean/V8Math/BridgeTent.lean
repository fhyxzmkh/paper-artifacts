import V8Math.TailBridge
import V8Math.TailMixed
import V8Math.SignBase

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def tent (x : ℝ) := max 0 (1-|x|/b.t)

def B (j : ℕ) := b.c * ∫ x, |x|^j * b.tent x ∂standardG

def C := b.c * ∫ x, x^2 * (b.tent x)^2 ∂standardG

theorem tent_cont : Continuous b.tent := by unfold tent; fun_prop

theorem tent_neg (x : ℝ) : b.tent (-x) = b.tent x := by simp [tent]

theorem tent_ge (x : ℝ) : 0 ≤ b.tent x := le_max_left _ _

theorem tent_le (x : ℝ) : b.tent x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) b.tp.le))

theorem tent_inside {x : ℝ} (hx : |x| ≤ b.t) : b.tent x = 1-|x|/b.t :=
  max_eq_right (sub_nonneg.mpr ((div_le_one b.tp).mpr hx))

theorem tent_outside {x : ℝ} (hx : b.t ≤ |x|) : b.tent x = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div b.tp).mpr hx))

theorem tent_width (x : ℝ) : |x| * b.tent x ≤ b.t/4 := by
  rcases le_total |x| b.t with h|h
  · rw [b.tent_inside h]
    have ht := b.tp
    field_simp
    nlinarith [sq_nonneg (b.t-2*|x|)]
  · rw [b.tent_outside h,mul_zero]
    exact div_nonneg b.tp.le (by norm_num)

theorem tent_integrable (j k : ℕ) :
    Integrable (fun x => |x|^j * b.tent x ^ k) standardG := by
  apply (standardG_power_int j).mono (by have := b.tent_cont; fun_prop)
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_abs,abs_of_nonneg (b.tent_ge x)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (b.tent_ge x) (b.tent_le x))

theorem tent_int (j : ℕ) : Integrable (fun x => |x|^j * b.tent x) standardG := by
  simpa only [pow_one] using b.tent_integrable j 1

theorem B_pos (j : ℕ) : 0 < b.B j := by
  apply mul_pos b.cp
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp_rw [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
  apply (integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) _) (b.tent_ge x)) (phi_pos x).le)
    (gaussian_integrable_density (b.tent_int j))).mpr
  have ho := isOpen_Ioo.measure_pos (μ := (volume : Measure ℝ)) (nonempty_Ioo.mpr b.tp)
  apply ho.trans_le (measure_mono _)
  intro x hx
  have ht : 0 < b.tent x := by
    have hh := hx.2
    rw [b.tent_inside (by rw [abs_of_pos hx.1]; exact hh.le)]
    exact sub_pos.mpr ((div_lt_one b.tp).mpr (by rw [abs_of_pos hx.1]; exact hh))
  exact (mul_pos (mul_pos (pow_pos (abs_pos.mpr hx.1.ne') _) ht) (phi_pos x)).ne'

end TailBridge

end
end V8.RealModel
