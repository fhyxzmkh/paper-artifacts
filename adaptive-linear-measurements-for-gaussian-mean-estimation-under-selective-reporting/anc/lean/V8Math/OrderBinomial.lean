import V8Math.OrderRecursion

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def binWeight (n j : ℕ) (x : ℝ) := (n.choose j:ℝ)*x^j*(1-x)^(n-j)

theorem weight_rec (n j : ℕ) (x : ℝ) :
    x*binWeight n j x+(1-x)*binWeight n (j+1) x = binWeight (n+1) (j+1) x := by
  unfold binWeight
  rcases lt_or_ge j n with h|h
  · rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,
      show n-j = (n-(j+1))+1 by omega,pow_succ (1-x),pow_succ x]
    ring
  · rw [Nat.choose_succ_succ,Nat.choose_eq_zero_of_lt (show n < j+1 by omega),
      Nat.add_sub_add_right,pow_succ x]
    push_cast
    ring

theorem chance_eq {x : ℝ} (hx : x ∈ Icc 0 1) (n j : ℕ) :
    chance n {j} x = binWeight n j x := by
  induction n generalizing j with
  | zero =>
    rw [chance_zero]
    cases j <;> simp [binWeight]
  | succ n ih =>
    rw [chance_step _ hx]
    cases j with
    | zero =>
      rw [show Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ by ext;simp,chance_none,ih]
      simp [binWeight,pow_succ,mul_comm]
    | succ j =>
      rw [show Nat.succ ⁻¹' ({j+1} : Set ℕ) = {j} by ext;simp,ih,ih]
      exact weight_rec n j x

theorem density_weight (n j : ℕ) : Continuous (binWeight n j) := by unfold binWeight;fun_prop

theorem weight_bounds {x : ℝ} (hx : x ∈ Icc 0 1) (n j : ℕ) :
    binWeight n j x ∈ Icc (0:ℝ) 1 := by
  rw [← chance_eq hx]
  exact chance_range _ _ _

end Ranks

end
end V8.RealModel
