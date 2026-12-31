import V8Math.SteinL1

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

theorem fairLaw_ae {X : Type} [MeasurableSpace X] {P Q : Measure X} {p : Bool × X → Prop}
    (ht : ∀ᵐ x ∂P, p (true,x)) (hf : ∀ᵐ x ∂Q, p (false,x)) : ∀ᵐ z ∂fairLaw P Q, p z := by
  have he (b : Bool) : MeasurableEmbedding (Prod.mk b : X → Bool × X) :=
    MeasurableEmbedding.id.prodMk_left b
  rw [← (he true).ae_map_iff (p := p)] at ht
  rw [← (he false).ae_map_iff (p := p)] at hf
  have ha := ae_add_measure_iff.mpr ⟨ht,hf⟩
  rw [ae_iff] at ha ⊢
  rw [fairLaw,smul_apply,ha,smul_zero]

namespace RampDuo

variable {I : Type} [Fintype I] (r : RampDuo I) {d : ℝ}

def slope (d : ℝ) (v : I → ℝ) (a : ℝ) (x : Bool × (I → ℝ)) :=
  a⁻¹*(r.relative d v a x-1)

theorem slope_meas (d : ℝ) (v : I → ℝ) (a : ℝ) : Measurable (r.slope d v a) :=
  ((r.relative_meas d v a).sub_const _).const_mul _

theorem slope_finite (hd : 0 < d) (v : I → ℝ) (a : ℝ) : UniformBound (r.slope d v a) :=
  (UniformBound.const _).mul ((r.relative_bound hd v a).sub (UniformBound.const _))

theorem slope_bound (hd : 0 < d) (v : I → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ a in 𝓝[≠] (0:ℝ), ∀ x, |r.slope d v a x| ≤ M := by
  obtain ⟨M,hm,h⟩ := r.relative_local hd v
  refine ⟨M,hm,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h] with a ha hh
  intro x
  have h₁ : a ≠ 0 := ha
  rw [slope,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr h₁),mul_comm]
  exact hh x

theorem slope_ae (hd : 0 < d) (v : I → ℝ) :
    ∀ᵐ x ∂r.law d, Tendsto (fun a => r.slope d v a x) (𝓝[≠] 0) (𝓝 (r.rate d v x)) := by
  have he : ∀ᵐ x ∂r.law d, HasDerivAt (fun a => r.relative d v a x) (r.rate d v x) 0 :=
    fairLaw_ae ((r.branch true).relative_deriv hd v) ((r.branch false).relative_deriv hd v)
  filter_upwards [he] with x hx
  rw [hasDerivAt_iff_tendsto_slope_zero] at hx
  simpa only [zero_add,relative_zero,smul_eq_mul,slope] using hx

theorem slope_test (hd : 0 < d) (v : I → ℝ) {f : Bool × (I → ℝ) → ℝ}
    (mf : Measurable f) (hf : UniformBound f) :
    Tendsto (fun a => ∫ x, f x*r.slope d v a x ∂r.law d) (𝓝[≠] 0)
      (𝓝 (∫ x, f x*r.rate d v x ∂r.law d)) := by
  obtain ⟨M,_,h⟩ := r.slope_bound hd v
  obtain ⟨C,hC,hf'⟩ := hf
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun a => (mf.mul (r.slope_meas d v a)).aestronglyMeasurable
  · refine ⟨C*M,?_⟩
    filter_upwards [h] with a ha
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hf' x) (ha x) (abs_nonneg _) hC
  filter_upwards [r.slope_ae hd v] with x hx
  exact hx.const_mul _

end RampDuo

end
end V8.RealModel
