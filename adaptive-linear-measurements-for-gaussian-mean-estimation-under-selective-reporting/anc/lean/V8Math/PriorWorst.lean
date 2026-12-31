import V8Math.NormalBayes

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N : ℕ} {d : (Fin N → ℝ) → ℝ} {w L : ℝ}

theorem prior_average_le {f : ℝ → ℝ} (hf : PriorIntegrable f)
    (hh : ∀ t ∈ Icc (-1:ℝ) 1, f t ≤ L) : priorAverage f ≤ L := by
  have h := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (show IntervalIntegrable (fun t => priorDensity t*f t) volume (-1) 1 from hf)
    (show IntervalIntegrable (fun t => priorDensity t*L) volume (-1) 1 from prior_integrable_const L)
    (fun t ht => mul_le_mul_of_nonneg_left (hh t ht) (prior_nonneg _))
  exact h.trans_eq (prior_expect_const L)

theorem normal_prior_worst (md : Measurable d) (bd : UniformBound d) (hw : 0 < w)
    (h : ∀ θ, |θ| ≤ w → (∫ x, (d x-θ)^2 ∂normalSample N θ) ≤ L) :
    w^2/(w^2*N+π^2) ≤ L := by
  have hi : PriorIntegrable (normalPrior md bd 0 w).loss :=
    (priorDensity_cont.mul (normalPrior_loss md bd 0 w)).intervalIntegrable _ _
  apply (normal_van_trees md bd 0 hw).trans
  apply prior_average_le hi
  intro t ht
  have ht' : |localCenter 0 w t| ≤ w := by
    rw [localCenter,zero_add,abs_mul,abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.mpr ht)
  exact h _ ht'

end
end V8.RealModel
