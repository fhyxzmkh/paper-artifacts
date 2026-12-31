import V8Math.SignProduct
import V8Math.AffineTilt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def corrDensity (v b t : ℝ) := Real.exp (-v^2/(1+b*t))/corrSd t
def corrQ (r : ℝ) := (1+r^2)/(1-r^2)
def corrC (v r : ℝ) := -v^2/(1-r^2)
def corrL (v b r : ℝ) := -(1+b)*v*r/(1-r^2)

variable {r b : ℝ}

theorem corrQ_pos (hr : |r| ≤ 0.8) : 0 < corrQ r := by
  have h : 0 < 1-r^2 := by rw [← corrSd_sq hr]; exact sq_pos_of_pos (corrSd_pos hr)
  unfold corrQ
  positivity

theorem signKernel_pair (v x : ℝ) (hb : |b| = 1) (hr : |r| ≤ 0.8) :
    signKernel v r x * signKernel v (b*r) x =
      (2/π)/(1-r^2) * Real.exp (corrC v r+corrL v b r*x+(1-corrQ r)*x^2/2) := by
  have hs : corrSd (b*r) = corrSd r := by
    rw [corrSd,corrSd,mul_pow,← sq_abs b,hb,one_pow,one_mul]
  have hπ : capBiasUnit^2 = 2/π := Real.sq_sqrt (by positivity)
  unfold signKernel corrArg
  rw [hs,tailSlope_eq,tailSlope_eq,div_mul_div_comm,mul_mul_mul_comm,← sq,← sq,hπ,
    corrSd_sq hr,← Real.exp_add,mul_div_right_comm]
  congr 2
  simp only [div_pow,corrSd_sq hr,corrC,corrL,corrQ]
  have hh : 0 < 1-r^2 := by rw [← corrSd_sq hr];exact sq_pos_of_pos (corrSd_pos hr)
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hb with rfl|rfl <;> field_simp <;> ring

theorem corr_exponent (v : ℝ) (hb : |b| = 1) (hr : |r| ≤ 0.8) :
    corrC v r+corrL v b r^2/(2*corrQ r) = -v^2/(1+b*r^2) := by
  have h : 0 < 1-r^2 := by rw [← corrSd_sq hr];exact sq_pos_of_pos (corrSd_pos hr)
  have hk : 0 < 1+r^2 := by positivity
  unfold corrC corrL corrQ
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with rfl|rfl
  · rw [one_mul]
    field_simp
    ring
  · simp [sub_eq_add_neg]

theorem corr_denominator (hr : |r| ≤ 0.8) :
    (1-r^2)*√(corrQ r) = corrSd (r^2) := by
  have h : 0 < 1-r^2 := by rw [← corrSd_sq hr];exact sq_pos_of_pos (corrSd_pos hr)
  rw [corrSd,← Real.sqrt_sq h.le,← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  unfold corrQ
  field_simp
  ring

theorem signKernel_expect (v : ℝ) (hb : |b| = 1) (hr : |r| ≤ 0.8) :
    (∫ x, signKernel v r x * signKernel v (b*r) x ∂standardG) =
      (2/π)*corrDensity v b (r^2) := by
  simp_rw [fun x => signKernel_pair v x hb hr]
  rw [integral_const_mul,gaussian_affine_tilt (corrQ_pos hr),corr_exponent v hb hr,
    div_mul_div_comm,corr_denominator hr,corrDensity,mul_div_assoc]

theorem corrDensity_cont (v : ℝ) (hb : |b| = 1) :
    ContinuousOn (corrDensity v b) (Icc 0 0.8) := by
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 0.8) : 0 < 1+b*x := by
    have he : |b*x| ≤ 0.8 := by rw [abs_mul,hb,one_mul,abs_of_nonneg hx.1];exact hx.2
    linarith [(abs_le.mp he).1]
  apply ContinuousOn.div
  · exact (continuousOn_const.div (by fun_prop) (fun x hx => (hp x hx).ne')).rexp
  · fun_prop
  · exact fun x hx => (corrSd_pos (show |x| ≤ 0.8 by rw [abs_of_nonneg hx.1];exact hx.2)).ne'

end
end V8.RealModel
