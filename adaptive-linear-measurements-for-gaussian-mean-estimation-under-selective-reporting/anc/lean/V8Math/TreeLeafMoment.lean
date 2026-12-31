import V8Math.SearchHits
import V8Math.TreeSummability

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 230000

namespace V8.RealModel
noncomputable section
namespace Search

private theorem prod_fin_eq_range {k : ℕ} (f : ℕ → ℝ) :
    (∏ j : Fin k, f j) = ∏ j ∈ Finset.range k, f j := by
  symm
  exact Finset.prod_range f

/-- The visits along an indexed leaf path follow the corresponding branching
probabilities exactly. Leaves in a block can share coins through their paths. -/
theorem visit_inverse_branch_product {k d : ℕ} (nodes : Fin k ↪ Fin d)
    (g : ℕ → ℕ) (pass : ℕ → Bool) {q : Fin d → ℝ}
    (hq : ∀ j : Fin k, q (nodes j) = branchProbability (g j) (pass j)) :
    (visitProbability (Finset.univ.map nodes) q)⁻¹ =
      ∏ j ∈ Finset.range k, branchInverse (g j) (pass j) := by
  rw [visitProbability,Finset.prod_map,← Finset.prod_inv_distrib]
  simp_rw [hq,← branchInverse_eq]
  exact prod_fin_eq_range (k:=k) (fun j => branchInverse (g j) (pass j))

theorem visit_inverse_branch_bound {k d : ℕ} (nodes : Fin k ↪ Fin d)
    (g : ℕ → ℕ) (pass : ℕ → Bool) {q : Fin d → ℝ}
    (hq : ∀ j : Fin k, q (nodes j) = branchProbability (g j) (pass j))
    (hg : ∀ j < k, 2 ≤ g j) :
    (visitProbability (Finset.univ.map nodes) q)⁻¹ ≤ (∏ j ∈ Finset.range k, (g j:ℝ))^2 := by
  rw [visit_inverse_branch_product nodes g pass hq]
  exact inverse_product_bound _ _ _ hg

theorem leaf_moments_by_failures {k d : ℕ} (nodes : Fin k ↪ Fin d)
    (g : ℕ → ℕ) (pass : ℕ → Bool) {q : Fin d → ℝ}
    (hq : ∀ j : Fin k, q (nodes j) = branchProbability (g j) (pass j))
    (hg : ∀ j < k, 2 ≤ g j) (hqa : ∀ j, q j ∈ Ioc (0:ℝ) 1) :
    let W := visitWeight (Finset.univ.map nodes) q
    let R := 2*∑ j ∈ Finset.range k,
      if pass j then 0 else (∏ x ∈ Finset.range (j+1), (g x:ℝ))^6
    (∫ u, (W u-1)^2 ∂uniformSample d) ≤ R ∧
      (∫ u, (W u-1)^4 ∂uniformSample d) ≤ R := by
  intro W R
  have hm := visit_weight_centered_moments (Finset.univ.map nodes) hqa
  let mass := visitProbability (Finset.univ.map nodes) q
  have hpos : 0 < mass := visit_probability_pos _ (fun j => (hqa j).1)
  have hiff : mass < 1 ↔ 1 < mass⁻¹ := by
    rw [← one_div,lt_div_iff₀ hpos,one_mul]
  have hb : (if mass < 1 then 2*(mass⁻¹)^3 else 0) ≤ R := by
    simp only [hiff]
    have he : (if 1 < mass⁻¹ then 2*(mass⁻¹)^3 else 0) =
        2*(if 1 < mass⁻¹ then (mass⁻¹)^3 else 0) := by split <;> simp
    rw [he]
    dsimp only [mass]
    rw [visit_inverse_branch_product nodes g pass hq]
    exact mul_le_mul_of_nonneg_left (inverse_product_failed_bound k g pass hg) (by norm_num)
  exact ⟨hm.1.trans hb,hm.2.trans hb⟩

end Search
end
end V8.RealModel

