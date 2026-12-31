import V8Math.FrameSlice

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → ι → ℝ} {f : ι → ℂ → ℝ}

theorem bounded_scale_int {h : ℝ → ℝ} (hc : Continuous h) (hb : UniformBound h) (a : ℝ) :
    Integrable (fun x : ℝ => h (a*x)) standardG :=
  (hb.comp (fun x : ℝ => a*x)).integrable (hc.comp (continuous_const.mul continuous_id)).measurable

theorem frame_slice_inner (ho : OrthoRows B) (hc : ∀ i, Continuous (f i))
    (hf : ∀ i z, 0 ≤ f i z) (hb : ∀ i, UniformBound (f i)) (x : κ → ℝ) :
    (∫ y, frameIntegrandC B f (pairToComplex (x,y)) ∂gaussianRows κ) ≤
      frameIntegrand B (fun i => complexSlice (√(leverage B i)) (f i)) x := by
  let g := fun i v => f i (complexStd (axisArg B i x,v))
  have hg (i) : Continuous (g i) :=
    (hc i).comp (complexStd_cont.comp (continuous_const.prodMk continuous_id))
  have bg (i) : UniformBound (g i) := (hb i).comp (fun v : ℝ => complexStd (axisArg B i x,v))
  have h := (real_frame_bound ho hg (fun i _ => hf i _)
    (fun i => bounded_scale_int (hg i) (bg i) _)).2
  simp_rw [frameIntegrandC,complexColumn_pairToComplex]
  exact h

theorem bounded_frame_complex (ho : OrthoRows B) (hc : ∀ i, Continuous (f i))
    (hf : ∀ i z, 0 ≤ f i z) (hb : ∀ i, UniformBound (f i)) :
    (∫ z, frameIntegrandC B f z ∂complexRows κ) ≤ frameMajorantC B f := by
  let g := fun i => complexSlice (√(leverage B i)) (f i)
  have hg (i) : Continuous (g i) := complexSlice_cont _ (hc i) (hb i)
  have bg (i) : UniformBound (g i) := complexSlice_bound _ (hb i)
  have h0 (i x) : 0 ≤ g i x := integral_nonneg (fun _ => hf i _)
  obtain ⟨hI,hM⟩ := real_frame_bound ho hg h0 (fun i => bounded_scale_int (hg i) (bg i) _)
  have hm := (frameIntegrandC_cont B hc).measurable
  have hp := pairToComplex_preserving κ
  have hi := hp.integrable_comp_of_integrable ((frameIntegrandC_bound B hb hf).integrable hm)
  rw [preserved_integral hp hm,integral_prod (fun p => frameIntegrandC B f (pairToComplex p)) hi]
  refine (integral_mono hi.integral_prod_left hI (frame_slice_inner ho hc hf hb)).trans
    (hM.trans_eq ?_)
  exact Finset.prod_congr rfl fun i _ => congrArg (fun v : ℝ => v ^ leverage B i)
    (complexSlice_mean _ (hc i) (hb i))

end
end V8.RealModel
