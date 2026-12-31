import V8Math.BudgetWeight
import V8Math.LargeLog
import V8Math.EdgePair

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- x = L_(m ε²) and z = L_(min(N,m w_(l+1)(x)) ε²).
    The only size restrictions are on m ε² and m ≤ N. -/
structure LinearWindow (N m l : ℕ) (ε x z : ℝ) : Prop where
  array : m ≤ N
  sel : ε ∈ Ioc (0:ℝ) (1/2)
  base : (m:ℝ)*ε^2 = exp (x^2/2)
  target : effective N m l x * ε^2 = exp (z^2/2)
  big : 256 ≤ x
  nz : 0 ≤ z

variable {N m l : ℕ} {ε x z : ℝ}

theorem effective_ge (l : ℕ) (hna : m ≤ N) (hx : 1 ≤ x) :
    (m:ℝ) ≤ effective N m l x :=
  le_min (by exact_mod_cast hna)
    (le_mul_of_one_le_right (by positivity) (roundWeight_one l hx))

theorem effective_sq (N m l : ℕ) (hx : 1 ≤ x) :
    effective N m l x ≤ (m:ℝ)*x^2 := by
  apply (min_le_right _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_self (sq_nonneg _) (depthAt_one _ hx)

theorem window_of_log (hna : m ≤ N) (he : ε ∈ Ioc (0:ℝ) (1/2))
    (hm : 1 ≤ (m:ℝ)*ε^2) (hx : 256 ≤ logScale (m*ε^2)) (l : ℕ) :
    LinearWindow N m l ε (logScale (m*ε^2))
      (logScale (effective N m l (logScale (m*ε^2))*ε^2)) := by
  have ht := effective_ge l hna (show 1 ≤ logScale (m*ε^2) by linarith)
  exact ⟨hna,he,logScale_size hm,logScale_size (hm.trans
    (mul_le_mul_of_nonneg_right ht (sq_nonneg _))),hx,sqrt_nonneg _⟩

namespace LinearWindow
variable (h : LinearWindow N m l ε x z)
include h

theorem xp : 0 < x := by linarith [h.big]

theorem ep : 0 < ε := h.sel.1

theorem z_lower : x ≤ z := by
  have hu := mul_le_mul_of_nonneg_right (effective_ge l h.array
    (show 1 ≤ x by linarith [h.big])) (sq_nonneg ε)
  rw [h.base,h.target,exp_le_exp] at hu
  nlinarith [h.nz,h.big]

theorem z_sq : z^2 ≤ x^2+4*log x := by
  have ht := mul_le_mul_of_nonneg_right (effective_sq N m l
    (show 1 ≤ x by linarith [h.big])) (sq_nonneg ε)
  rw [h.target,mul_right_comm,h.base] at ht
  have hh := log_le_log (exp_pos _) ht
  rw [log_exp,log_mul (exp_pos _).ne' (pow_pos h.xp _).ne',log_pow,log_exp] at hh
  norm_num at hh
  linarith

theorem z_upper : z ≤ 2*x := by
  nlinarith [h.z_sq,h.big,log_le_sub_one_of_pos h.xp]

theorem zp : 0 < z := h.xp.trans_le h.z_lower

end LinearWindow

end
end V8.RealModel
