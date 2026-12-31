import V8Math.SumDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- equal.tex, Lemma on summing moment-matched laws. The finite divergence
    relation is given by an actual nonnegative density relative to the
    standard Gaussian. It is single-valued by gaussianChiSquare_unique.
    The output divergence is proved finite as part of the conclusion. -/
theorem paper_conv {A : Measure ℝ} [IsProbabilityMeasure A] {b k : ℕ} (hb : 0 < b)
    {d : ℝ} (hm : MatchesGaussian A k) (hd : GaussianChiSquare A d) :
    ∃ dSum : ℝ, GaussianChiSquare (standardizedLaw A b) dSum ∧
      √dSum ≤ ∑ j ∈ Finset.Icc 1 b, (b.choose j : ℝ) * (√d)^j *
        ((j:ℝ)/b)^(((j*(k+1) : ℕ):ℝ)/2) := by
  obtain ⟨f,hf,_,hp,he,hzero,ed⟩ := gaussianChiSquare_excess hd hm
  refine ⟨_,standardized_chi hb (addSignal_lp hf) hp he,?_⟩
  rw [Real.sqrt_sq (norm_nonneg _),ed,Real.sqrt_sq (norm_nonneg _)]
  apply le_trans (tensor_excess_bound hb hf)
  have hset : Finset.Icc 1 b = Finset.Ico 1 (b+1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  rw [hset,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j+1 ≤ b := Finset.mem_range.mp hj
  rw [Nat.add_comm 1 j,Real.rpow_div_two_eq_sqrt _ (by positivity),
    Real.rpow_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_left (partialTensor_norm (Nat.succ_pos j) hle hf hzero)
    (Nat.cast_nonneg _)

end
end V8.RealModel
