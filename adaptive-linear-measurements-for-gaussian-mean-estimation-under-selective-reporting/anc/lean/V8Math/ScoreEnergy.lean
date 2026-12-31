import V8Math.PairScoreVariance
import V8Math.ExplicitScore

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem score_projection_eq {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {A : (κ → ℝ) → ℝ} (ha : IsProjectedScore B A) (hi : MemLp A 2 (gaussianRows κ)) :
    hi.toLp A = reportProjection ho (rawSignScore_lp.toLp _) := by
  let g := reportProjection ho (rawSignScore_lp.toLp _)
  have he : A =ᵐ[gaussianRows κ] g := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hi.integrable (by norm_num))
      ((Lp.memLp g).integrable (by norm_num))
    intro s hs _
    exact (ha.2 s hs).trans (reportProjection_integral ho rawSignScore_lp hs).symm
  exact Lp.ext (hi.coeFn_toLp.trans he)

theorem realLp_square {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : (∫ z, f z^2 ∂μ) = ‖hf.toLp f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  simp only [RCLike.inner_apply,conj_trivial,hz,sq]

theorem score_projection_second {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2)
    {A : (κ → ℝ) → ℝ} (ha : IsProjectedScore B A) (hi : MemLp A 2 (gaussianRows κ)) :
    (∫ z, A z^2 ∂gaussianRows κ) ≤ reportTrace B*pairScoreVariance := by
  rw [realLp_square hi,score_projection_eq ho ha hi]
  apply (cap_linear_bound ho hl rawSignScore_lp rawSignScore_mean rawSignScore_centered).trans
  rw [← pairScoreVariance_eq,halfNoise]
  exact le_of_eq (by ring)

theorem score_projection_19 {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19)
    {A : (κ → ℝ) → ℝ} (ha : IsProjectedScore B A) (hi : MemLp A 2 (gaussianRows κ)) :
    (∫ z, A z^2 ∂gaussianRows κ) ≤ 19*pairScoreVariance :=
  (score_projection_second ho hl ha hi).trans
    (mul_le_mul_of_nonneg_right hr (by linarith [pairScoreVariance_band.1]))

end
end V8.RealModel
