import V8Math.WeakScale

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def weakLowerFactor := 2^36 * weakCut
def weakAverageFactor := 2+log (exp 1+weakCut)

variable {N m r : ℕ} {ε : ℝ}

theorem weak_large_order (hd : BudgetDomain N m ε) (hr : 1 ≤ r) (hu : weakCut ≤ m*ε^2) :
    weakTerm m ε ≤ 16*batchMinimax N m r ε ∧
    countRisk m ε (logScale (m*ε^2)-2) ≤ 8*weakTerm m ε := by
  obtain ⟨hx,hl,hh⟩ := weakLog_scale hu
  obtain ⟨h1,h2,h3⟩ := weakLog_large hu
  obtain ⟨h4,_,_,_,h5⟩ := weak_large_bounds hr hd.2.1 hd.2.2 (weakCut_one.trans hu) hx
  have h0 : 0 < log (m*ε^2) := by linarith
  have hp : 0 < log (exp 1+m*ε^2) := by linarith
  have hn : 0 ≤ weakLeading m ε := div_nonneg (sq_nonneg _) (by positivity)
  have ht : weakTerm m ε ≤ 8*weakLeading m ε := by
    rw [weakTerm,weakLeading,← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
    have hs : ε^2 ≤ 4*radius ε^2 := by nlinarith only [(radius_compare hd.2.2).1,hd.2.2.1]
    linarith only [mul_le_mul hs h2 h0.le (show 0 ≤ 4*radius ε^2 by positivity)]
  have hk : weakLeading m ε ≤ 4*weakTerm m ε := by
    rw [weakTerm,weakLeading,← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    have hs := pow_le_pow_left₀ (radius_bounds hd.2.2.1 hd.2.2.2).1.le (radius_compare hd.2.2).2 2
    linarith only [mul_le_mul hs h3 hp.le (sq_nonneg _)]
  constructor
  · linarith only [h4,ht,mul_le_mul_of_nonneg_right hl hn]
  · linarith only [h5,hk,mul_le_mul_of_nonneg_right hh hn]

theorem weak_small_order (hd : BudgetDomain N m ε) (hr : 1 ≤ r) (hu : m*ε^2 ≤ weakCut) :
    weakTerm m ε ≤ (2^35*weakCut)*batchMinimax N m r ε ∧
    subsetMinimax N m r ε ≤ weakAverageFactor*weakRate N m ε := by
  have ht : ε^2/(2^35*weakCut) ≤ batchMinimax N m r ε := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact bounded_batch_lower hd.2.2 weakCut_one hu _ _
  have hc := weakCut_one
  have hp : 0 < weakCut := by linarith
  rw [div_le_iff₀ (by positivity),mul_comm (batchMinimax _ _ _ _)] at ht
  refine ⟨(weakTerm_le _ _).trans ht,?_⟩
  apply (average_subset (hd.1.trans hd.2.1) hd.1 hr (show ε ∈ Ioc (0:ℝ) 1 from
    ⟨hd.2.2.1,by linarith [hd.2.2.2]⟩)).trans
  have hh := mul_le_of_le_one_left hd.2.2.1.le biasUnit_bounds.2.2.2
  have hm := pow_le_pow_left₀ (mul_nonneg biasUnit_pos.le hd.2.2.1.le) hh 2
  have hj : 0 ≤ log (exp 1+weakCut) := log_nonneg (by linarith [exp_pos 1])
  have he : (1+ε)/N ≤ 2*(1/(N:ℝ)) := by
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith [hd.2.2.2]) (by positivity)
  unfold weakAverageFactor weakRate
  linarith [weakTerm_small hu,weakTerm_nn m ε,
    mul_nonneg hj (show 0 ≤ 1/(N:ℝ) by positivity)]

end
end V8.RealModel
