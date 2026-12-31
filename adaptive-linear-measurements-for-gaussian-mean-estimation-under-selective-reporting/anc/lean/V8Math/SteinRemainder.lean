import V8Math.SteinLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {d : ℝ}
    {r : RampDuo I} {b g : (J → ℝ) → ℝ}

theorem posterior_remainder (ho : OrthoRows B) (hd : 0 < d)
    (h : ConditionalView (steinRead B) (r.law d) fairSign b) (hb : UniformBound b)
    (u : J → ℝ) (v : I → ℝ) (mg : Measurable g) (hg : UniformBound g) :
    Tendsto (fun a => ∫ x, postGap b u a (steinRead B x)*g (steinRead B x)*
      r.slope d v a x ∂r.law d) (𝓝[≠] 0) (𝓝 0) := by
  let T := steinRead B
  obtain ⟨M,hM,hm⟩ := r.slope_bound hd v
  obtain ⟨C,hC,hg'⟩ := hg
  have hl := (posterior_l1 ho hd h hb u).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have ht := (hl.mul_const C).mul_const M
  rw [zero_mul,zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hm] with a ha
  have mt := steinRead_meas B
  have hi := ((postGap_bound hb u a).comp T).integrable
    ((postGap_meas h.1 u a).comp mt) (μ := r.law d)
  have hj := (UniformBound.mul_integrable (f := g ∘ T)
    ⟨C,hC,fun x => hg' (T x)⟩ (mg.comp mt) hi)
  have hk := (r.slope_finite hd v a).mul_integrable (r.slope_meas _ _ _) hj
  rw [Real.norm_eq_abs,← integral_mul_const,← integral_mul_const]
  apply (abs_integral_le_integral_abs).trans
  exact integral_mono hk.abs ((hi.abs.mul_const C).mul_const M) fun x => by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hg' (T x)) (abs_nonneg _))
      (ha x) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hC)

end
end V8.RealModel
