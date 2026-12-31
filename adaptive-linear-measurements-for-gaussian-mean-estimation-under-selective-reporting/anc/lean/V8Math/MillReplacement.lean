import V8Math.MillReplace

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {h : ℝ → ℝ} {z : ℝ}

theorem mill_replacement (hh : BandShape h) (hz : |z| ≤ 2.25) :
    |millA h z-millA signStep z| ≤ 69*capBiasUnit*(1-shapeBias h) ∧
    |millB2 h z-millB2 signStep z| ≤ 800*0.012*capBiasUnit*(1-shapeBias h)+1/10^16 := by
  have ht := mill_shift_small hz
  have hl : 0 ≤ capBiasUnit*(1-shapeBias h) :=
    mul_nonneg biasUnit_pos.le (sub_nonneg.mpr (abs_le.mp hh.bias_bound).2)
  constructor
  · have hf := mill_replace_sum hh ht (Or.inl rfl)
    simp only [pow_one,millMoveCost,ite_true,Bool.false_eq_true,ite_false] at hf
    rw [millA,millA,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.012),
      div_le_iff₀ (by norm_num)]
    linarith only [hf,mul_le_mul_of_nonneg_right mill_pair_constants.1.le hl]
  have hg := mill_replace_sum hh ht (Or.inr rfl)
  simp only [millMoveCost,show (2:ℕ) ≠ 1 by decide,ite_false,Bool.false_eq_true,ite_true] at hg
  unfold millB2
  linarith only [hg,mul_le_mul_of_nonneg_right mill_pair_constants.2.le hl]

def MillQuadrature : Prop := ∀ z : ℝ, |z| ≤ 2.25 →
    |millA signStep z| ≤ 0.74 ∧ 2*z*millA signStep z+millB2 signStep z ≤ millPoly z

theorem mill_reduction {N k : ℕ} (hN : 1000000 ≤ N) (hk : k ≤ 100)
    (hq : MillQuadrature) :
    subsetMinimax N (2*k+1) 2 0.012/millUnit^2 ≤ millCeiling N k := by
  apply mill_subset_transfer hN hk
  intro h hh
  apply mill_trial_uniform (mill_pilot_size hN hk) hk _ hh
  intro f hf _ y hy
  exact mill_poly_estimate (millBudget_range hk) (sub_nonneg.mpr (abs_le.mp hf.bias_bound).2)
    (hq y hy).1 (hq y hy).2 (mill_replacement hf hy).1 (mill_replacement hf hy).2

end
end V8.RealModel
