import V8Math.WeakConstant

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rateThreshold (m : ℕ) (ε : ℝ) :=
  if (m:ℝ)*ε^2 ≤ weakCut then 0 else logScale (m*ε^2)-2

variable {N m r : ℕ} {ε : ℝ}

theorem weak_order_upper (hd : BudgetDomain N m ε) (hr : 1 ≤ r) :
    subsetMinimax N m r ε ≤ weakUpperFactor * weakRate N m ε := by
  rcases le_total (m*ε^2) weakCut with h|h
  · exact (weak_small_order hd hr h).2.trans
      (mul_le_mul_of_nonneg_right weak_factors.2.2.1 (weakRate_nn _ _ _))
  have ht : weakTerm m ε ≤ weakRate N m ε := le_add_of_nonneg_left (by positivity)
  exact ((subset_count hd.2.2.1.le hr hd.2.1 _).trans (weak_large_order hd hr h).2).trans
    (mul_le_mul weak_factors.2.1 ht (weakTerm_nn _ _) (by linarith [weak_factors.2.1]))

theorem weak_count_order (hn : 1 ≤ N) (he : ε ∈ Ioc (0:ℝ) (1/2)) :
    weakRate N N ε ≤ weakLowerFactor*thresholdMinimax N ε ∧
    countRisk N ε (rateThreshold N ε) ≤ weakUpperFactor * weakRate N N ε := by
  have hd : BudgetDomain N N ε := ⟨hn,le_rfl,he⟩
  constructor
  · exact (weak_order_lower hd (le_refl 1)).trans (mul_le_mul_of_nonneg_left
      ((batch_le_subset N N 1 ε).trans (subset_threshold he.1.le (le_refl 1) le_rfl))
      weak_factors.1.le)
  unfold rateThreshold
  split
  · rename_i h
    exact (small_threshold_order hn he h).trans
      (mul_le_mul_of_nonneg_right weak_factors.2.2.2 (weakRate_nn _ _ _))
  · rename_i h
    have ht : weakTerm N ε ≤ weakRate N N ε := le_add_of_nonneg_left (by positivity)
    exact (weak_large_order hd (le_refl 1) (le_of_not_ge h)).2.trans
      (mul_le_mul weak_factors.2.1 ht (weakTerm_nn _ _) (by linarith [weak_factors.2.1]))

theorem paper_weak_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N m ε, BudgetDomain N m ε →
        c*weakRate N m ε ≤ adaptiveMinimax N m ε ∧ adaptiveMinimax N m ε ≤ fixedMinimax N m ε ∧
        fixedMinimax N m ε ≤ C*weakRate N m ε) ∧
      (∀ N ε, 1 ≤ N → ε ∈ Ioc (0:ℝ) (1/2) →
        c*weakRate N N ε ≤ thresholdMinimax N ε ∧
        thresholdMinimax N ε ≤ countRisk N ε (rateThreshold N ε) ∧
        countRisk N ε (rateThreshold N ε) ≤ C*weakRate N N ε) := by
  have hp := weak_factors.1
  refine ⟨weakLowerFactor⁻¹,weakUpperFactor,inv_pos.mpr hp,by linarith [weak_factors.2.1],?_,?_⟩
  · intro N m ε hd
    have h := (batch_le_subset N m 1 ε).trans (weak_order_upper hd (le_refl 1))
    rw [batch_fixed] at h
    rw [← batch_all,inv_mul_le_iff₀ hp]
    exact ⟨weak_order_lower hd hd.1,batch_le_fixed _ _ hd.1 _,h⟩
  · intro N ε hn he
    rw [inv_mul_le_iff₀ hp]
    exact ⟨(weak_count_order hn he).1,threshold_le _ _ _,(weak_count_order hn he).2⟩

end
end V8.RealModel
