import V8Math.SignalSecond
import V8Math.ScoreKernel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gaussian_affine_tilt {q : ℝ} (hq : 0 < q) (c l : ℝ) :
    (∫ x, Real.exp (c+l*x+(1-q)*x^2/2) ∂standardG) =
      Real.exp (c+l^2/(2*q))/√q := by
  let f := fun y : ℝ => Real.exp ((1-q)*(y-l/q)^2/2)
  have hf := shiftLikelihood_integral (l/q) (f := f) (by unfold f; fun_prop)
  have he (x : ℝ) : Real.exp (c+l*x+(1-q)*x^2/2) =
      Real.exp (c+l^2/(2*q)) * (shiftLikelihood (l/q) x * f x) := by
    unfold f shiftLikelihood
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul,hf]
  simp only [f,add_sub_cancel_right,gaussian_quadratic_tilt hq,mul_one_div]

end
end V8.RealModel
