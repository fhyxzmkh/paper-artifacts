import V8Math.SteinPosterior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {d : ℝ}
    {r : RampDuo I} {b g : (J → ℝ) → ℝ}

omit [Fintype J] in
theorem postGap_meas (mb : Measurable b) (u : J → ℝ) (a : ℝ) : Measurable (postGap b u a) :=
  (shiftPost_meas mb u a).sub mb

omit [Fintype J] in
theorem postGap_bound (hb : UniformBound b) (u : J → ℝ) (a : ℝ) :
    UniformBound (postGap b u a) := (shiftPost_bound hb u a).sub hb

theorem posterior_gap (ho : OrthoRows B) (hd : 0 < d)
    (h : ConditionalView (steinRead B) (r.law d) fairSign b) (hb : UniformBound b)
    (u : J → ℝ) (a : ℝ) (mg : Measurable g) (hg : UniformBound g) :
    (∫ x, postGap b u a (steinRead B x)*g (steinRead B x) ∂r.law d) =
    ∫ x, (fairSign x-shiftPost b u a (steinRead B x))*g (steinRead B x)*
      (r.relative d (rowMix B u) a x-1) ∂r.law d := by
  let T := steinRead B
  let f := fun x => (fairSign x-b (T x))*g (T x)
  let k := fun x => (fairSign x-shiftPost b u a (T x))*g (T x)
  let R := r.relative d (rowMix B u) a
  have mt := steinRead_meas B
  have ht := shifted_posterior ho hd h hb u a mg hg
  have he : (∫ x, f x ∂r.law d) = 0 :=
    h.centered mt fairSign_meas fairSign_bound hb mg ((hg.comp T).integrable (mg.comp mt))
  have hi : Integrable f (r.law d) :=
    ((fairSign_bound.sub (hb.comp T)).mul (hg.comp T)).integrable
      ((fairSign_meas.sub (h.1.comp mt)).mul (mg.comp mt))
  have hk : Integrable k (r.law d) :=
    ((fairSign_bound.sub ((shiftPost_bound hb u a).comp T)).mul (hg.comp T)).integrable
      ((fairSign_meas.sub ((shiftPost_meas h.1 u a).comp mt)).mul (mg.comp mt))
  have hl : Integrable (fun x => k x*R x) (r.law d) :=
    (r.relative_bound hd _ _).mul_integrable (r.relative_meas d _ _) hk
  have e₁ (x) : postGap b u a (steinRead B x)*g (steinRead B x) = f x-k x := by
    unfold f k postGap T;ring
  have e₂ (x) : (fairSign x-shiftPost b u a (steinRead B x))*g (steinRead B x)*
      (r.relative d (rowMix B u) a x-1) = k x*R x-k x := by rw [mul_sub,mul_one]
  simp_rw [e₁,e₂]
  rw [integral_sub hi hk,integral_sub hl hk,he]
  exact congrArg (fun v => v-∫ x, k x ∂r.law d) ht.symm

end
end V8.RealModel
