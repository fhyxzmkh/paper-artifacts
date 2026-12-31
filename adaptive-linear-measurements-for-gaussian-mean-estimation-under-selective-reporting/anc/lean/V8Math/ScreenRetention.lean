import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open scoped BigOperators
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

/-- A real-valued binomial weight for the screening calculation. -/
def screenBinomialWeight (n k : ℕ) (p : ℝ) :=
  (n.choose k:ℝ)*p^k*(1-p)^(n-k)

/-- Bernstein polynomial of the capped identity on the binomial grid. -/
def screenRetention (r : ℕ) (α p : ℝ) :=
  ∑ k ∈ Finset.range (r+1), screenBinomialWeight r k p*min α ((k:ℝ)/(r:ℝ))

private theorem screen_retain_coeff (n k : ℕ) (α : ℝ) :
    (n.choose k:ℝ)*min 1 (α*(n+1)/(k+1)) =
      ((n+1).choose (k+1):ℝ)*min α ((k+1)/(n+1)) := by
  have h := Nat.add_one_mul_choose_eq n k
  have h₀ : ((n:ℝ)+1)*(n.choose k:ℝ) = ((n+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
    exact_mod_cast h
  have hn : ((n:ℝ)+1) ≠ 0 := by positivity
  have hk : ((k:ℝ)+1) ≠ 0 := by positivity
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _),
    mul_min_of_nonneg _ _ (Nat.cast_nonneg _),mul_one,min_comm]
  congr 1
  · rw [← mul_div_assoc]
    apply (div_eq_iff hk).2
    linear_combination α*h₀
  · rw [← mul_div_assoc]
    apply (eq_div_iff hn).2
    linear_combination h₀

/-- The screen qualification factor and the correction gate give the exact polynomial
in manuscript equation eq:retain. The correction block has n reports and r=n+1. -/
theorem screen_retention_eq (n : ℕ) (α p : ℝ) (hα : 0 ≤ α) :
    p*(∑ k ∈ Finset.range (n+1), screenBinomialWeight n k p*
      min 1 (α*(n+1)/(k+1))) = screenRetention (n+1) α p := by
  unfold screenRetention
  rw [Finset.sum_range_succ' (f:=fun k => screenBinomialWeight (n+1) k p*min α ((k:ℝ)/(↑(n+1):ℝ))),Finset.mul_sum]
  have hzero : screenBinomialWeight (n+1) 0 p*min α ((0:ℝ)/(↑(n+1):ℝ)) = 0 := by
    rw [zero_div,min_eq_right hα,mul_zero]
  simp only [Nat.cast_zero,hzero,add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : n+1-(k+1) = n-k := Nat.add_sub_add_right n 1 k
  simp only [screenBinomialWeight,Nat.cast_add,Nat.cast_one,hs,pow_succ]
  have he := screen_retain_coeff n k α
  linear_combination (p^k*p*(1-p)^(n-k))*he

end
end V8.RealModel

#print axioms V8.RealModel.screen_retention_eq
