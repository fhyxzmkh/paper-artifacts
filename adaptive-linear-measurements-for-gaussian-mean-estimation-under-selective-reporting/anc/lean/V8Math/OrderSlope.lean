import V8Math.OrderTransform

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def shape (n j : ℕ) (x : ℝ) := x*density n j x
def logDensity (n j : ℕ) (y : ℝ) := shape n j (surv y)

theorem shape_eq (n j : ℕ) (x : ℝ) :
    shape n j x = (((n:ℝ)+1)*n.choose j)*(x^(j+1)*(1-x)^(n-j)) := by
  unfold shape density binWeight
  rw [pow_succ]
  ring

theorem choose_identity (n j : ℕ) : (n.choose (j+1):ℝ)*((j:ℝ)+1) =
    n.choose j*((n-j:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq _ _

theorem shape_deriv (n j : ℕ) (x : ℝ) :
    HasDerivAt (shape n j) (((j:ℝ)+1)*(density n j x-density n (j+1) x)) x := by
  have h : shape n j = fun y =>
      (((n:ℝ)+1)*n.choose j)*(y^(j+1)*(1-y)^(n-j)) := funext (shape_eq _ _)
  rw [h]
  convert (((hasDerivAt_id' x).pow (j+1)).mul
    (((hasDerivAt_id' x).const_sub 1).pow (n-j))).const_mul
      (((n:ℝ)+1)*n.choose j) using 1
  simp only [density,binWeight,Nat.add_sub_cancel,Pi.pow_apply,Nat.cast_add,Nat.cast_one,
    Nat.sub_sub,mul_one]
  linear_combination -((n:ℝ)+1)*x^(j+1)*(1-x)^(n-(j+1))*choose_identity n j

theorem log_deriv (n j : ℕ) (y : ℝ) :
    HasDerivAt (logDensity n j) (((j:ℝ)+1)*(logDensity n (j+1) y-logDensity n j y)) y := by
  convert (shape_deriv n j (surv y)).comp y (surv_deriv y) using 1
  · rfl
  unfold logDensity shape
  ring

end Ranks

end
end V8.RealModel
