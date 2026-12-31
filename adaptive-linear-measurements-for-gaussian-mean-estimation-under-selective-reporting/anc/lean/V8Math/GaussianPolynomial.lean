import V8Math.OddTailMoments
import Mathlib.Analysis.Real.Pi.Bounds

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def expCut (n : ℕ) (u : ℝ) := ∑ k ∈ Finset.range n, u^k/(k.factorial:ℝ)
def tailCut (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n,
  x*((-x^2/2)^k/(k.factorial:ℝ))/(2*k+1:ℝ)
def stdPeak := (√(2*π))⁻¹
def polyError := (2:ℝ)*10^61/(Nat.factorial 61:ℝ)

theorem expCut_error (n : ℕ) (u : ℝ) (hu : |u|/(n+1:ℝ) ≤ 1/2) :
    |Real.exp u-expCut n u| ≤ |u|^n/(n.factorial:ℝ)*2 := by
  have h := Complex.exp_bound' (n := n) (x := u)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,Nat.cast_succ] using hu)
  have he : (expCut n u : ℂ) =
      ∑ k ∈ Finset.range n, (u:ℂ)^k/(k.factorial:ℂ) := by
    simp only [expCut,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [← he,← Complex.ofReal_exp,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact h

theorem expCut_sixty {u : ℝ} (hu : |u| ≤ 10) :
    |Real.exp u-expCut 61 u| ≤ polyError := by
  refine (expCut_error 61 u (by norm_num;linarith)).trans ?_
  unfold polyError
  have hp : 0 < (Nat.factorial 61:ℝ) := by positivity
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 61) (by norm_num))) hp.le

theorem polyError_small : polyError < 1/10^21 := by
  unfold polyError
  norm_num [Nat.factorial]

theorem peak_interval : 0.39894228040143 < stdPeak ∧ stdPeak < 0.39894228040144 := by
  have hp : 0 < √(2*π) := by positivity
  unfold stdPeak
  rw [← one_div,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [Real.pi_lt_d20]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [Real.pi_gt_d20]

theorem tailCut_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (tailCut n) (expCut n (-x^2/2)) x := by
  apply HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun k x => x*((-x^2/2)^k/(k.factorial:ℝ))/(2*k+1:ℝ))
  intro k _
  have he (y : ℝ) : y*((-y^2/2)^k/(k.factorial:ℝ))/(2*k+1:ℝ) =
      ((-1/2)^k/(k.factorial:ℝ)/(2*k+1:ℝ))*y^(2*k+1) := by
    rw [pow_succ y (2*k),pow_mul,show -y^2/2=(-1/2)*y^2 by ring,mul_pow]
    ring
  simp_rw [he]
  have h := ((hasDerivAt_id' x).pow (2*k+1)).const_mul ((-1/2)^k/(k.factorial:ℝ)/(2*k+1:ℝ))
  convert h using 1
  · simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      pow_mul,mul_one]
    rw [show -x^2/2=(-1/2)*x^2 by ring,mul_pow]
    field_simp

end
end V8.RealModel
