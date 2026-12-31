import V8Math.WeakOrder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def weakCountFactor := (4*log (exp 1+weakCut)+2/Q 1)/H (-1)^2
def weakUpperFactor := 8+weakAverageFactor+weakCountFactor

theorem weak_factors :
    0 < weakLowerFactor ∧ 8 ≤ weakUpperFactor ∧
    weakAverageFactor ≤ weakUpperFactor ∧ weakCountFactor ≤ weakUpperFactor := by
  have hp : 0 < weakCut := by linarith [weakCut_one]
  have hl := log_nonneg (show 1 ≤ exp 1+weakCut by linarith [weakCut_one,exp_pos 1])
  have hq := Q_pos 1
  have hc : 0 ≤ weakCountFactor := by unfold weakCountFactor;positivity
  have ha : 0 ≤ weakAverageFactor := by unfold weakAverageFactor;linarith
  unfold weakLowerFactor weakUpperFactor
  exact ⟨by positivity,by linarith,by linarith,by linarith⟩

variable {N m r : ℕ} {ε : ℝ}

theorem small_threshold_order (hn : 1 ≤ N) (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : N*ε^2 ≤ weakCut) :
    countRisk N ε 0 ≤ weakCountFactor*weakRate N N ε := by
  have hr := (countRisk_le hn ⟨he.1.le,he.2⟩ 0).trans (count hn ⟨he.1.le,he.2⟩ _)
  rw [zero_add,zero_sub] at hr
  apply hr.trans
  rw [weakCountFactor,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hp := Q_pos 1
  have hs := pow_le_pow_left₀ (radius_bounds he.1 he.2).1.le (radius_compare he).2 2
  have hl := log_nonneg (show 1 ≤ exp 1+weakCut by linarith [weakCut_one,exp_pos 1])
  have hw := weakTerm_nn N ε
  rw [weakRate,show 2/(N*Q 1) = 2/Q 1*(1/(N:ℝ)) by ring]
  linarith only [hs,weakTerm_small hu,mul_nonneg hl (by positivity : 0 ≤ 1/(N:ℝ)),
    mul_nonneg (by positivity : 0 ≤ 2/Q 1) hw]

theorem weak_order_lower (hd : BudgetDomain N m ε) (hr : 1 ≤ r) :
    weakRate N m ε ≤ weakLowerFactor*batchMinimax N m r ε := by
  let R := batchMinimax N m r ε
  have h8 := (sampling_lower (hd.1.trans hd.2.1) hd.2.2.1.le).trans (individual_le_batch N m r ε)
  have h : 1/(N:ℝ) ≤ 8*R := by
    rw [show 1/(N:ℝ) = 8*(1/(8*N:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left h8 (by norm_num)
  have hn : 0 ≤ R := le_trans (by positivity) h8
  have hu : weakTerm m ε ≤ (2^35*weakCut)*R := by
    rcases le_total (m*ε^2) weakCut with ht|ht
    · exact (weak_small_order hd hr ht).1
    exact (weak_large_order hd hr ht).1.trans (mul_le_mul_of_nonneg_right
      (by linarith [weakCut_one]) hn)
  change 1/(N:ℝ) + weakTerm m ε ≤ (2^36*weakCut)*R
  linarith [mul_le_mul_of_nonneg_right weakCut_one hn]

end
end V8.RealModel
