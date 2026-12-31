import V8Math.DecayField
import V8Math.GaussianScore

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def expBudget (C p : ℝ) := C*phi 0*exp ((p+1)^2/2)

theorem expBudget_bound {C p : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    C*exp (p* |x|)*phi x ≤ expBudget C p*exp (-|x|) := by
  have hp : phi x = phi 0*exp (-x^2/2) := by
    rw [phi_eq,phi_eq 0]
    norm_num
  rw [hp,show C*exp (p* |x|)*(phi 0*exp (-x^2/2)) =
    C*phi 0*(exp (p* |x|)*exp (-x^2/2)) by ring,expBudget,mul_assoc (C*phi 0),
    ← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (phi_pos 0).le)
  apply exp_le_exp.mpr
  nlinarith only [sq_nonneg (|x|-(p+1)),sq_abs x]

theorem expBudget_plus {C p h : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h) (x : ℝ) :
    (|x|+h)*(C*exp (p* |x|))*phi x ≤ expBudget ((1+h)*C) (p+1)*exp (-|x|) := by
  have h1 := one_le_exp_iff.mpr (abs_nonneg x)
  have hi : |x|+h ≤ (1+h)*exp |x| := by
    nlinarith only [add_one_le_exp |x|,hh,mul_le_mul_of_nonneg_left h1 hh]
  apply le_trans _ (expBudget_bound (p := p+1) (C := (1+h)*C) (by positivity) x)
  rw [add_mul p,one_mul,exp_add]
  apply mul_le_mul_of_nonneg_right _ (phi_pos _).le
  exact (mul_le_mul_of_nonneg_right hi (mul_nonneg hC (exp_pos _).le)).trans_eq (by ring)

end
end V8.RealModel
