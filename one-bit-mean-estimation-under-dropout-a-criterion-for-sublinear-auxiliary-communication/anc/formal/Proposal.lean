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

/-- A nonuniform cell proposal. For a cell with b successes the local
    rank table allocates exactly (m+1)b/m units of weight there. -/
theorem importance_cell {ι : Type*} (I : Finset ι) (g : ι → ℝ) (b m p z : ℝ)
    (hb : 1 ≤ b) (hm : 0 < m) (hp : 0 < p)
    (hg : ∀ i ∈ I, 0 ≤ g i ∧ g i ≤ 1)
    (hs : (∑ i ∈ I, g i)/(m+1)=b/m) :
    let W := fun i => 2*z*(b+1)*g i/((m+1)*p)
    (∀ f : ι → ℝ, (1/2:ℝ)*(p/(b+1))*(∑ i ∈ I, W i*f i) =
      z/(m+1)*(∑ i ∈ I, g i*f i)) ∧
    (1/2:ℝ)*(p/(b+1))*(∑ i ∈ I, (W i)^2) ≤ 4*z^2*(b/m)^2/p := by
  intro W
  have hb' : 0 < b+1 := by linarith
  have hb0 : 0 < b := by linarith
  constructor
  · intro f
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold W
    field_simp
  have hx (i : ι) (hi : i ∈ I) :
      (1/2:ℝ)*(p/(b+1))*(W i)^2 ≤ (2*z^2*(b+1)/((m+1)^2*p))*g i := by
    have ht : (g i)^2 ≤ g i := by nlinarith [(hg i hi).1,(hg i hi).2]
    unfold W
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ z^2*(b+1) by positivity)]
  rw [mul_sum]
  refine (sum_le_sum hx).trans ?_
  rw [← mul_sum,(div_eq_iff (by positivity : m+1≠0)).mp hs]
  have hh : (b+1)*m ≤ 2*b*(m+1) := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ z^2*b by positivity)]

/-- Mix half a known histogram envelope with half the uniform law. -/
theorem mixture_cost {ι : Type*} (I : Finset ι) (a p : ι → ℝ) (D : ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hp : ∀ i ∈ I, 0 < p i)
    (ht : ∑ i ∈ I, a i = 1)
    (hd : ∀ i ∈ I, a i ≤ D*p i) :
    ∑ i ∈ I, (a i)^2/p i ≤ D := by
  calc
    _ ≤ ∑ i ∈ I, D*a i := by
      apply sum_le_sum
      intro i hi
      rw [div_le_iff₀ (hp i hi)]
      nlinarith [mul_le_mul_of_nonneg_left (hd i hi) (ha i hi)]
    _ = D := by rw [← mul_sum,ht,mul_one]

/-- Change at most two entries in a sample mean of values in a
    unit interval. In applications the forced sample contains a given pair. -/
theorem force_two {x y m : ℝ} (_hm : 0 < m) (h : |x-y| ≤ 2/m) :
    y^2 ≤ 2*x^2+8/m^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,div_pow] at he
  simp only [div_eq_mul_inv] at he ⊢
  nlinarith [sq_nonneg (2*x-y)]

theorem pair_collision {ι : Type*} (I : Finset ι)
    (a p pairs diag : ι → ℝ) (D m e s : ℝ)
    (hm : 0 < m) (he : 0 ≤ e) (hp : ∀ i ∈ I, 0 < p i)
    (hpi : ∀ i ∈ I, 1 ≤ 2*s*p i) (hd : ∀ i ∈ I, 0 ≤ diag i)
    (hs : ∑ i ∈ I, diag i = m*e)
    (hD : ∑ i ∈ I, (a i)^2/p i ≤ D)
    (hpair : ∀ i ∈ I, pairs i ≤ m^2*(a i)^2*(2*e+8/m^2)) :
    (∑ i ∈ I, (diag i+pairs i)/(m^2*p i)) ≤
      2*s*(e/m)+D*(2*e+8/m^2) := by
  simp_rw [add_div]
  rw [sum_add_distrib]
  apply add_le_add
  · calc
      _ ≤ ∑ i ∈ I, 2*s/m^2*diag i := by
        apply sum_le_sum
        intro i hi
        have := hp i hi
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right (hpi i hi) (hd i hi)]
      _ = _ := by rw [← mul_sum,hs]; field_simp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hD
      (show 0 ≤ 2*e+8/m^2 by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have := hp i hi
    rw [div_le_iff₀ (by positivity : 0 < m^2*p i)]
    exact (hpair i hi).trans (le_of_eq (by field_simp))
end Dropout

#print axioms Dropout.importance_cell
#print axioms Dropout.mixture_cost
#print axioms Dropout.force_two
#print axioms Dropout.pair_collision
