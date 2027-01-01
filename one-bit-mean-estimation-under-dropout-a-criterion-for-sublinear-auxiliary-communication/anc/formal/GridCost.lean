import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
open Finset
set_option maxHeartbeats 1200000
noncomputable section
namespace Dropout

def bv (a : ℝ) := a*(1-a)
def shared (a b : ℝ) := min a b-a*b

theorem distinct_slots {n a b : ℝ} (hn : 2 ≤ n) :
    (n*a*(n*b) - n*min a b)/(n*(n-1)) - a*b = -shared a b/(n-1) := by
  have h : 0 < n := by linarith
  have h1 : 0 < n-1 := by linarith
  unfold shared
  field_simp
  ring

theorem two_cuts (a b : ℝ) :
    bv a+bv b-2*shared a b = bv |a-b| := by
  unfold bv shared
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Twice the numerator of the variance. The sum over all ordered pairs
    includes the diagonal, whose distance cost is zero. -/
theorem grid_identity {ι : Type*} (I : Finset ι) (a : ι → ℝ) (n : ℝ) :
    2*(n*(∑ i ∈ I, bv (a i)) - ∑ i ∈ I, ∑ j ∈ I, shared (a i) (a j)) =
    2*(n-I.card)*(∑ i ∈ I, bv (a i)) + ∑ i ∈ I, ∑ j ∈ I, bv |a i-a j| := by
  simp_rw [← two_cuts]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,← mul_sum]
  ring

theorem spread_term {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a : ι → ℝ) (s : ℝ) (hs : 0 < s) (he : (I.card:ℝ)=s)
    (hd : ∀ i ∈ I, ∀ j ∈ I, |a i-a j| ≤ 2/s) :
    (∑ i ∈ I, ∑ j ∈ I, bv |a i-a j|) ≤ 2*(s-1) := by
  have h (i) (hi : i ∈ I) :
      (∑ j ∈ I, bv |a i-a j|) ≤ s*(2/s)-2/s := by
    calc
      _ ≤ ∑ j ∈ I, (2/s-(if j=i then 2/s else 0)) := by
        apply sum_le_sum
        intro j hj
        by_cases h : j=i
        · simp [h,bv]
        · rw [ite_eq_right h,sub_zero]
          unfold bv
          nlinarith [hd i hi j hj, sq_nonneg |a i-a j|]
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,he,sum_ite_eq',ite_eq_left hi]
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [sum_const,nsmul_eq_mul,he]
  field_simp

theorem conditional_grid_variance {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a : ι → ℝ) (s n V : ℝ) (hs : 2 ≤ s) (hn : s ≤ n) (he : (I.card:ℝ)=s)
    (hd : ∀ i ∈ I, ∀ j ∈ I, |a i-a j| ≤ 2/s)
    (hvar : (n-1)*V = n*(∑ i ∈ I, bv (a i)) - ∑ i ∈ I, ∑ j ∈ I, shared (a i) (a j)) :
    V ≤ (1-s/n)*s/2+1 := by
  have hp : 0 < s := by linarith
  have h0 : 0 < n := by linarith
  have hx := spread_term I a s hp he hd
  have hy := grid_identity I a n
  rw [he,← hvar] at hy
  have hq : (∑ i ∈ I, bv (a i)) ≤ s/4 := by
    calc
      _ ≤ ∑ _i ∈ I, (1/4:ℝ) := sum_le_sum fun i _ => by
        unfold bv; nlinarith [sq_nonneg (a i-1/2)]
      _ = _ := by rw [sum_const,nsmul_eq_mul,he];ring
  have hz : (n-1)*V ≤ (n-s)*s/4+(n-1) := by
    linarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hn)]
  have hk : n-s = n*(1-s/n) := by field_simp
  rw [hk] at hz
  have hc : 0 ≤ (1-s/n)*s :=
    mul_nonneg (sub_nonneg.mpr ((div_le_one h0).mpr hn)) hp.le
  apply le_of_mul_le_mul_left _ (by linarith : 0 < n-1)
  nlinarith [mul_nonneg (show 0 ≤ n-2 by linarith) hc]

theorem balanced_cells (n s : ℝ) (hn : s ≤ n) (hs : 0 < s) (a : ℝ)
    (h : a ≤ n/s+1) : a/n ≤ 2/s := by
  have h0 := hs.trans_le hn
  have hx : a-1 ≤ n/s := by linarith
  rw [le_div_iff₀ hs] at hx
  field_simp
  nlinarith
end Dropout

#print axioms Dropout.distinct_slots
#print axioms Dropout.two_cuts
#print axioms Dropout.grid_identity
#print axioms Dropout.spread_term
#print axioms Dropout.conditional_grid_variance
#print axioms Dropout.balanced_cells
