import V8Math.OrderBinomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.Bernstein

open Set Polynomial
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def bernsteinSum (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1), C (a j)*bernsteinPolynomial ℝ n j

theorem bernsteinSum_eval (n : ℕ) (a : ℕ → ℝ) (p : ℝ) :
    (bernsteinSum n a).eval p = ∑ j ∈ Finset.range (n+1), a j*Ranks.binWeight n j p := by
  change (evalRingHom p) (∑ j ∈ Finset.range (n+1), C (a j)*bernsteinPolynomial ℝ n j) = _
  rw [map_sum]
  change (∑ j ∈ Finset.range (n+1), (C (a j)*bernsteinPolynomial ℝ n j).eval p) = _
  simp only [eval_mul,eval_C]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Ranks.binWeight,bernsteinPolynomial,eval_mul,eval_pow,eval_X,eval_sub,eval_one,eval_natCast]

theorem bernsteinSum_derivative (n : ℕ) (a : ℕ → ℝ) :
    (bernsteinSum (n+1) a).derivative =
      C (n+1:ℝ)*bernsteinSum n (fun j => a (j+1)-a j) := by
  let B := fun i => bernsteinPolynomial ℝ n i
  have hB : B (n+1)=0 := by
    change bernsteinPolynomial ℝ n (n+1)=0
    simp [bernsteinPolynomial]
  have hcast : ((n+1:ℕ):ℝ[X]) = C (n+1:ℝ) := by simp
  unfold bernsteinSum
  rw [Polynomial.derivative_sum,Finset.sum_range_succ']
  simp only [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    bernsteinPolynomial.derivative_succ,bernsteinPolynomial.derivative_zero,Nat.add_sub_cancel]
  simp_rw [hcast]
  change (∑ j ∈ Finset.range (n+1), C (a (j+1))*(C (n+1:ℝ)*(B j-B (j+1))))+
    C (a 0)*(-C (n+1:ℝ)*B 0) =
    C (n+1:ℝ)*∑ j ∈ Finset.range (n+1), C (a (j+1)-a j)*B j
  have hShift : (∑ j ∈ Finset.range (n+1), C (a (j+1))*B (j+1)) + C (a 0)*B 0 =
      ∑ j ∈ Finset.range (n+1), C (a j)*B j := by
    calc
      _ = ∑ j ∈ Finset.range ((n+1)+1), C (a j)*B j := by rw [Finset.sum_range_succ' (f:=fun j => C (a j)*B j)]
      _ = _ := by rw [Finset.sum_range_succ,hB,mul_zero,add_zero]
  let c := C (n+1:ℝ)
  have h₁ (j : ℕ) : C (a (j+1))*(c*(B j-B (j+1))) =
      c*(C (a (j+1))*B j-C (a (j+1))*B (j+1)) := by ring
  have h₂ (j : ℕ) : C (a (j+1)-a j)*B j = C (a (j+1))*B j-C (a j)*B j := by
    rw [map_sub,sub_mul]
  change (∑ j ∈ Finset.range (n+1), C (a (j+1))*(c*(B j-B (j+1))))+
    C (a 0)*(-c*B 0) = c*∑ j ∈ Finset.range (n+1), C (a (j+1)-a j)*B j
  simp_rw [h₁,h₂,← Finset.mul_sum,Finset.sum_sub_distrib]
  linear_combination -c*hShift

theorem bernsteinSum_deriv (n : ℕ) (a : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (fun x => (bernsteinSum (n+1) a).eval x)
      ((n+1:ℝ)*(bernsteinSum n (fun j => a (j+1)-a j)).eval p) p := by
  simpa only [bernsteinSum_derivative,eval_mul,eval_C] using
    (bernsteinSum (n+1) a).hasDerivAt p

theorem bernsteinSum_monotone {n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i, a i ≤ a (i+1)) :
    MonotoneOn (fun p => (bernsteinSum n a).eval p) (Icc 0 1) := by
  cases n with
  | zero =>
    simp [bernsteinSum,bernsteinPolynomial,monotoneOn_const]
  | succ n =>
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1)
      (fun p _ => (bernsteinSum_deriv n a p).continuousAt.continuousWithinAt)
      (fun p _ => (bernsteinSum_deriv n a p).differentiableAt.differentiableWithinAt)
    intro p hp
    have hp' : p ∈ Icc (0:ℝ) 1 := interior_subset hp
    rw [(bernsteinSum_deriv n a p).deriv,bernsteinSum_eval]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg ?_)
    intro i _
    exact mul_nonneg (sub_nonneg.mpr (ha i)) (Ranks.weight_bounds hp' n i).1

theorem bernsteinSum_concave {n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i, a (i+2)-a (i+1) ≤ a (i+1)-a i) :
    ConcaveOn ℝ (Icc 0 1) (fun p => (bernsteinSum n a).eval p) := by
  rcases n with _|n
  · rw [show (fun p => (bernsteinSum 0 a).eval p) = fun _ : ℝ => a 0 by
      funext p; simp [bernsteinSum,bernsteinPolynomial]]
    exact concaveOn_const _ (convex_Icc (0:ℝ) 1)
  rcases n with _|n
  · have e : deriv (fun x => (bernsteinSum 1 a).eval x) = fun _ => a 1-a 0 := by
      funext x
      rw [(bernsteinSum_deriv 0 a x).deriv,bernsteinSum_eval]
      simp [Ranks.binWeight]
    apply concaveOn_of_deriv2_nonpos' (convex_Icc (0:ℝ) 1)
      (fun p _ => (bernsteinSum_deriv 0 a p).differentiableAt.differentiableWithinAt)
    · rw [e]
      exact differentiableOn_const _
    · intro p _
      rw [Function.iterate_succ_apply',Function.iterate_one,e,deriv_const]
  · let b := fun j => a (j+1)-a j
    have e :
        deriv (fun x => (bernsteinSum (n+1+1) a).eval x) =
          fun x => ((n+1:ℕ)+1:ℝ)*(bernsteinSum (n+1) b).eval x :=
      funext fun x => (bernsteinSum_deriv (n+1) a x).deriv
    apply concaveOn_of_deriv2_nonpos' (convex_Icc (0:ℝ) 1)
      (fun p _ => (bernsteinSum_deriv (n+1) a p).differentiableAt.differentiableWithinAt)
    · rw [e]
      intro p _
      exact ((bernsteinSum_deriv n b p).const_mul _).differentiableAt.differentiableWithinAt
    intro p hp'
    rw [Function.iterate_succ_apply',Function.iterate_one,e,
      ((bernsteinSum_deriv n b p).const_mul _).deriv,bernsteinSum_eval]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos ?_))
    intro i _
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha i)) (Ranks.weight_bounds hp' n i).1

def gain (r : ℕ) (α p : ℝ) := (bernsteinSum r (fun i => min α ((i:ℝ)/r))).eval p

theorem gain_monotone (r : ℕ) (α : ℝ) : MonotoneOn (gain r α) (Icc 0 1) := by
  apply bernsteinSum_monotone
  intro i
  exact min_le_min_left _ (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg r))

theorem gain_concave (r : ℕ) (α : ℝ) : ConcaveOn ℝ (Icc 0 1) (gain r α) := by
  apply bernsteinSum_concave
  intro i
  let u := fun k : ℕ => min α ((k:ℝ)/r)
  have hα : (u (i+2)+u i)/2 ≤ α := by
    linarith only [min_le_left α (((i+2:ℕ):ℝ)/r),min_le_left α ((i:ℝ)/r)]
  have hb : (u (i+2)+u i)/2 ≤ ((i+1:ℕ):ℝ)/r := by
    have he : (((i+2:ℕ):ℝ)/r+(i:ℝ)/r)/2 = ((i+1:ℕ):ℝ)/r := by push_cast; ring
    rw [← he]
    exact div_le_div_of_nonneg_right (add_le_add (min_le_right _ _) (min_le_right _ _)) (by norm_num)
  have h := le_min hα hb
  change u (i+2)-u (i+1) ≤ u (i+1)-u i
  change (u (i+2)+u i)/2 ≤ u (i+1) at h
  linarith only [h]

end ScreenGrid
end
end V8.RealModel
