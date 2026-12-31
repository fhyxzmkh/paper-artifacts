import V8Math.FrameLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology
variable {ι κ : Type} [Fintype κ] [Fintype ι] {B : κ → ι → ℝ} {f : ι → ℝ → ℝ}

theorem frameIntegrand_cont (B : κ → ι → ℝ) (hc : ∀ i, Continuous (f i)) :
    Continuous (frameIntegrand B f) :=
  continuous_finsetProd Finset.univ fun i _ =>
    ((hc i).comp (axisArg_cont B i)).rpow_const (fun _ => Or.inr (leverage_nonneg B i))

theorem frameIntegrand_nonneg (B : κ → ι → ℝ) (hf : ∀ i x, 0 ≤ f i x) (x : κ → ℝ) :
    0 ≤ frameIntegrand B f x :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hf i _) _

theorem frameIntegrand_smooth_int (B : κ → ι → ℝ) (u : ι → HeatDatum) :
    Integrable (frameIntegrand B (fun i => (u i).f)) (gaussianRows κ) := by
  have he : frameIntegrand B (fun i => (u i).f) =
      fun x => frameProduct B u (0,x) := by
    funext x
    simp only [frameProduct_eq,angleHeat_zero,frameIntegrand]
  rw [he]
  exact ((frameProduct_bound B u).comp (fun x : κ → ℝ => (0,x))).integrable
    ((frameProduct_cont B u).comp (continuous_const.prodMk continuous_id)).measurable

/-- Gaussian Brascamp–Lieb for unnormalized columns, including columns of norm zero. -/
theorem real_frame_bound (ho : OrthoRows B) (hc : ∀ i, Continuous (f i))
    (hf : ∀ i x, 0 ≤ f i x)
    (hi : ∀ i, Integrable (fun y => f i (√(leverage B i)*y)) standardG) :
    Integrable (frameIntegrand B f) (gaussianRows κ) ∧
      (∫ x, frameIntegrand B f x ∂gaussianRows κ) ≤ frameMajorant B f := by
  choose u hu hl using fun i => heat_approximation (hc i) (hf i)
  let v := fun n i => u i n
  let g := fun n i => (v n i).f
  have hlim (x : κ → ℝ) : Tendsto (fun n => frameIntegrand B (g n) x)
      atTop (𝓝 (frameIntegrand B f x)) := by
    exact tendsto_finsetProd (f := fun i n => g n i (axisArg B i x)^leverage B i)
      Finset.univ fun i _ => (Real.continuous_rpow_const (leverage_nonneg B i)).continuousAt.tendsto.comp
        (hl i (axisArg B i x))
  have hb : Tendsto (fun n => frameMajorant B (g n)) atTop (𝓝 (frameMajorant B f)) := by
    exact tendsto_finsetProd
      (f := fun i n => (∫ y, g n i (√(leverage B i)*y) ∂standardG)^leverage B i)
      Finset.univ fun i _ => (Real.continuous_rpow_const (leverage_nonneg B i)).continuousAt.tendsto.comp
        (heat_approx_mean (hu i) (hl i) (hi i))
  exact integral_le_via_fatou (u := fun n => frameIntegrand B (g n))
    (frameIntegrand_cont B hc).measurable (frameIntegrand_nonneg B hf)
    (fun n => frameIntegrand_smooth_int B (v n))
    (fun n => frameIntegrand_nonneg B (f := g n)
      (fun i x => (v n i).mp.le.trans ((v n i).lower x))) hlim
    (fun n => gaussian_frame_smooth B (v n) ho) hb

end
end V8.RealModel
