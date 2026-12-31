import V8Math.QuadShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def tailCurvature (x : ℝ) := -(x * tailSlope x)
def twiceRaised (x : ℝ) :=
  quadHermite x * oddGaussianTail x - 2*x*tailSlope x + tailCurvature x

theorem tailCurvature_bound (x : ℝ) : |tailCurvature x| ≤ 0.49 := by
  have h : x^2 ≤ Real.exp (x^2-1) := by linarith [Real.add_one_le_exp (x^2-1)]
  have h0 : x^2 * Real.exp (-x^2) ≤ Real.exp (-1) := by
    have hx := mul_le_mul_of_nonneg_right h (Real.exp_pos (-x^2)).le
    rwa [← Real.exp_add,show x^2-1 + -x^2 = -1 by ring] at hx
  have ha := mul_le_mul h0 biasUnit_bounds.2.1 (sq_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_neg (1:ℝ)] at ha
  have he : (Real.exp 1)⁻¹*0.63662 ≤ (0.49:ℝ)^2 := by
    rw [inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.exp_one_gt_d9]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,tailCurvature,neg_sq,mul_pow,tailSlope_eq,mul_pow,sq (Real.exp _),← Real.exp_add,
    add_halves]
  exact le_trans (le_of_eq (by ring)) (ha.trans he)

theorem twiceRaised_meas : Measurable twiceRaised := by
  have hs := tailSlope_meas
  have ht := oddGaussianTail_meas
  unfold twiceRaised tailCurvature quadHermite
  fun_prop

theorem raisedTail_deriv (x : ℝ) :
    HasDerivAt raisedTail (oddGaussianTail x+2*x*tailSlope x) x := by
  have h : HasDerivAt oddGaussianTail (tailSlope x) x := dOddGaussianTail x
  convert ((hasDerivAt_id' x).mul h).sub (dTailSlope x) using 1
  · rfl
  · ring

theorem tiltTail_first (x a : ℝ) :
    HasDerivAt (fun t => tiltTranslate t oddGaussianTail x) (tiltTranslate a raisedTail x) a :=
  tiltTranslate_deriv (g := tailSlope) dOddGaussianTail x a

theorem tiltTail_second (x a : ℝ) :
    HasDerivAt (fun t => tiltTranslate t raisedTail x) (tiltTranslate a twiceRaised x) a := by
  have h := tiltTranslate_deriv (g := fun z => oddGaussianTail z+2*z*tailSlope z)
    raisedTail_deriv x a
  have he : twiceRaised = fun y => y*raisedTail y-(oddGaussianTail y+2*y*tailSlope y) := by
    funext y
    unfold twiceRaised raisedTail quadHermite tailCurvature
    ring
  rw [he]
  exact h

end
end V8.RealModel
