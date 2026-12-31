import V8Math.SteinDirection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {d : ℝ}
    {r : RampDuo I} {b g : (J → ℝ) → ℝ}

omit [Fintype J] in
theorem RampDuo.coordinate_deriv (r : RampDuo I) (hd : 0 < d) (B : J → I → ℝ) (i : I)
    (mb : Measurable b) (hb : UniformBound b) :
    HasDerivAt (fun a => ∫ x, shiftPost b (readColumn B i) a (steinRead B x)*r.kernel d i x ∂r.law d)
      (∫ x, b (steinRead B x)*x.2 i ∂r.law d) 0 := by
  let F := fun x => b (observeRows B x)
  have mf : Measurable F := mb.comp (observeRows_meas B)
  have hf : UniformBound F := hb.comp (observeRows B)
  have ht (s : Bool) := (r.branch s).kernel_difference hd i mf hf
  have h := ((ht true).add (ht false)).div_const 2
  have hp := steinRead_meas B
  have hi (a : ℝ) := ((((shiftPost_bound hb (readColumn B i) a).comp (steinRead B)).mul
      (r.kernel_bound hd i)).integrable
      (((shiftPost_meas mb _ _).comp hp).mul (r.kernel_meas _ _)) (μ := r.law d))
  have hj : Integrable (fun x => b (steinRead B x)*x.2 i) (r.law d) :=
    ((hb.comp (steinRead B)).two (mb.comp hp)).integrable_mul (r.read_lp _ i)
  have mg : Measurable (fun x => b (steinRead B x)*x.2 i) :=
    (mb.comp hp).mul ((measurable_pi_apply _).comp measurable_snd)
  have me (a : ℝ) : Measurable (fun x =>
      shiftPost b (readColumn B i) a (steinRead B x)*r.kernel d i x) :=
    ((shiftPost_meas mb (readColumn B i) a).comp hp).mul (r.kernel_meas d i)
  have he (a : ℝ) := fairLaw_mean (me a) (hi a)
  have he' (a : ℝ) (x : I → ℝ) :
      F (x+a • unitRow i) = shiftPost b (readColumn B i) a (observeRows B x) := by
    unfold F shiftPost
    rw [observe_line,observe_unit]
  simp only [Pi.add_apply,he'] at h
  simp_rw [RampDuo.law,he,fairLaw_mean mg hj]
  exact h

theorem coordinate_gradient (ho : OrthoRows B) (hd : 0 < d)
    (h : ConditionalView (steinRead B) (r.law d) fairSign b) (hb : UniformBound b)
    (i : I) (hg : ConditionalView (steinRead B) (r.law d) (r.kernel d i) g) (bg : UniformBound g) :
    (∫ x, b (steinRead B x)*x.2 i ∂r.law d) =
    ∫ x, (fairSign x-b (steinRead B x))*g (steinRead B x)*
      r.rate d (rowMix B (readColumn B i)) x ∂r.law d :=
  (r.coordinate_deriv hd B i h.1 hb).unique
    (posterior_test_deriv ho hd h hb _ (r.kernel_meas _ _) (r.kernel_bound hd _) hg bg)

end
end V8.RealModel
