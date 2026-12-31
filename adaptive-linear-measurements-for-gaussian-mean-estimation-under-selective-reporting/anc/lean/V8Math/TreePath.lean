import V8Math.TreeCost
import V8Math.SearchMoments

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section
namespace Search

/-- Inverse visitation factor on a single branch. -/
def branchInverse (g : ℕ) (passed : Bool) : ℝ := if passed then 1 else 2*g

theorem branchInverse_eq (g : ℕ) (passed : Bool) :
    branchInverse g passed = (branchProbability g passed)⁻¹ := by
  cases passed <;> simp [branchInverse,branchProbability,one_div]

theorem branchInverse_le {g : ℕ} (hg : 2 ≤ g) (passed : Bool) :
    1 ≤ branchInverse g passed ∧ branchInverse g passed ≤ (g:ℝ)^2 := by
  have h : 2 ≤ (g:ℝ) := by exact_mod_cast hg
  cases passed
  · simp only [branchInverse,Bool.false_eq_true,ite_false]
    exact ⟨by linarith,by nlinarith only [mul_nonneg (show 0 ≤ (g:ℝ) by linarith) (sub_nonneg.mpr h)]⟩
  · simp only [branchInverse,ite_true]
    exact ⟨le_refl 1,by nlinarith only [h,sq_nonneg ((g:ℝ)-2)]⟩

theorem inverse_product_bound (d : ℕ) (g : ℕ → ℕ) (pass : ℕ → Bool)
    (hg : ∀ j < d, 2 ≤ g j) :
    (∏ j ∈ Finset.range d, branchInverse (g j) (pass j)) ≤
      (∏ j ∈ Finset.range d, (g j:ℝ))^2 := by
  rw [← Finset.prod_pow]
  gcongr with j hj
  · exact fun j hj => zero_le_one.trans (branchInverse_le (hg j (Finset.mem_range.mp hj)) _).1
  · exact (branchInverse_le (hg j (Finset.mem_range.mp hj)) _).2

/-- The final failed test determines the inverse product. The sum assigns its
cost to that level, with each earlier failure contributing a nonnegative term. -/
theorem inverse_product_failed_bound (d : ℕ) (g : ℕ → ℕ) (pass : ℕ → Bool)
    (hg : ∀ j < d, 2 ≤ g j) :
    let inv := ∏ j ∈ Finset.range d, branchInverse (g j) (pass j)
    (if 1 < inv then inv^3 else 0) ≤
      ∑ j ∈ Finset.range d, if pass j then 0 else (∏ k ∈ Finset.range (j+1), (g k:ℝ))^6 := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro inv
    have hg' : ∀ j < d, 2 ≤ g j := fun j hj => hg j (hj.trans (Nat.lt_succ_self d))
    rw [Finset.sum_range_succ]
    cases hPass : pass d
    · simp only [Bool.false_eq_true,ite_false]
      have hu : inv ≤ (∏ k ∈ Finset.range (d+1), (g k:ℝ))^2 :=
        inverse_product_bound _ _ _ hg
      have hprod : 0 ≤ ∏ k ∈ Finset.range (d+1), (g k:ℝ) :=
        Finset.prod_nonneg (fun _ _ => by positivity)
      have hsum : 0 ≤
          ∑ j ∈ Finset.range d, if pass j then 0 else (∏ k ∈ Finset.range (j+1), (g k:ℝ))^6 :=
        Finset.sum_nonneg (fun j _ => by split <;> positivity)
      split_ifs with h
      · have hp := pow_le_pow_left₀ (zero_le_one.trans h.le) hu 3
        rw [← pow_mul] at hp
        exact hp.trans (le_add_of_nonneg_left hsum)
      · exact add_nonneg hsum (pow_nonneg hprod _)
    · have he : inv = ∏ j ∈ Finset.range d, branchInverse (g j) (pass j) := by
        dsimp only [inv]
        rw [Finset.prod_range_succ,hPass]
        simp [branchInverse]
      simpa only [ite_true,add_zero,he] using ih hg'

end Search
end
end V8.RealModel

