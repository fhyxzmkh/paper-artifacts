import V8Math.SteinRemainder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {d : ℝ}
    {r : RampDuo I} {b g : (J → ℝ) → ℝ}

theorem posterior_direction (ho : OrthoRows B) (hd : 0 < d)
    (h : ConditionalView (steinRead B) (r.law d) fairSign b) (hb : UniformBound b)
    (u : J → ℝ) (mg : Measurable g) (hg : UniformBound g) :
    Tendsto (fun a => a⁻¹ * ∫ x, postGap b u a (steinRead B x)*g (steinRead B x) ∂r.law d)
      (𝓝[≠] 0) (𝓝 (∫ x, (fairSign x-b (steinRead B x))*g (steinRead B x)*
        r.rate d (rowMix B u) x ∂r.law d)) := by
  let T := steinRead B
  let v := rowMix B u
  let F := fun x => (fairSign x-b (T x))*g (T x)
  have mt := steinRead_meas B
  have mf : Measurable F := (fairSign_meas.sub (h.1.comp mt)).mul (mg.comp mt)
  have hf : UniformBound F := (fairSign_bound.sub (hb.comp T)).mul (hg.comp T)
  have hl := (r.slope_test hd v mf hf).sub (posterior_remainder ho hd h hb u v mg hg)
  rw [sub_zero] at hl
  apply hl.congr'
  apply Eventually.of_forall
  intro a
  have hi := (hf.mul (r.slope_finite hd v a)).integrable
    (mf.mul (r.slope_meas d v a)) (μ := r.law d)
  have hj := ((((postGap_bound hb u a).comp T).mul (hg.comp T)).mul
    (r.slope_finite hd v a)).integrable
    ((((postGap_meas h.1 u a).comp mt).mul (mg.comp mt)).mul (r.slope_meas d v a)) (μ := r.law d)
  dsimp only
  rw [posterior_gap ho hd h hb u a mg hg,← integral_const_mul,← integral_sub hi hj]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [F,postGap,RampDuo.slope,T,v]
  ring

theorem posterior_test_deriv (ho : OrthoRows B) (hd : 0 < d)
    (h : ConditionalView (steinRead B) (r.law d) fairSign b) (hb : UniformBound b)
    (u : J → ℝ) {k : Bool × (I → ℝ) → ℝ} (mk : Measurable k) (hk : UniformBound k)
    (hg : ConditionalView (steinRead B) (r.law d) k g) (bg : UniformBound g) :
    HasDerivAt (fun a => ∫ x, shiftPost b u a (steinRead B x)*k x ∂r.law d)
      (∫ x, (fairSign x-b (steinRead B x))*g (steinRead B x)*r.rate d (rowMix B u) x ∂r.law d) 0 := by
  have mt := steinRead_meas B
  have hi (a) := (((shiftPost_bound hb u a).comp (steinRead B)).mul hk).integrable
    (((shiftPost_meas h.1 u a).comp mt).mul mk) (μ := r.law d)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (posterior_direction ho hd h hb u hg.1 bg).congr'
  apply Eventually.of_forall
  intro a
  have he := hg.test mt mk hk (postGap_meas h.1 u a)
    (((postGap_bound hb u a).comp (steinRead B)).integrable ((postGap_meas h.1 u a).comp mt))
  simp only [zero_add,smul_eq_mul,← integral_sub (hi a) (hi 0),← he]
  apply congrArg (a⁻¹ * ·)
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [postGap,shiftPost,sub_mul]

end
end V8.RealModel
