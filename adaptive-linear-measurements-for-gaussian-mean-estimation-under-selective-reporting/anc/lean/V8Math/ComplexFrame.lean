import V8Math.FrameBounded

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → ι → ℝ} {f : ι → ℂ → ℝ}

open scoped Topology

theorem frameMajorantC_mono {g : ι → ℂ → ℝ} (hg : ∀ i z, 0 ≤ g i z)
    (hle : ∀ i z, g i z ≤ f i z) (mg : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (fun z : ℂ => f i ((√(leverage B i):ℂ)*z)) complexG) :
    frameMajorantC B g ≤ frameMajorantC B f := by
  apply Finset.prod_le_prod₀
  · intro i _
    exact Real.rpow_nonneg (integral_nonneg (fun _ => hg _ _)) _
  intro i _
  have h : Integrable (fun z : ℂ => g i ((√(leverage B i):ℂ)*z)) complexG := by
    apply (hi i).mono' ((mg i).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      dsimp only [Function.comp_apply,Pi.mul_apply,id_eq]
      rw [Real.norm_of_nonneg (hg _ _)]
      exact hle _ _
  exact Real.rpow_le_rpow (integral_nonneg fun _ => hg i _)
    (integral_mono h (hi i) (fun _ => hle i _)) (leverage_nonneg B i)

/-- Two independent real copies give the Gaussian product inequality
    for complex linear forms with real coefficients. -/
theorem complex_frame_bound (ho : OrthoRows B) (hc : ∀ i, Continuous (f i))
    (hf : ∀ i z, 0 ≤ f i z)
    (hi : ∀ i, Integrable (fun z : ℂ => f i ((√(leverage B i):ℂ)*z)) complexG) :
    Integrable (frameIntegrandC B f) (complexRows κ) ∧
    (∫ z, frameIntegrandC B f z ∂complexRows κ) ≤ frameMajorantC B f := by
  let g := fun (n : ℕ) i z => min (n:ℝ) (f i z)
  have mg (n i) : Continuous (g n i) := continuous_const.min (hc i)
  have hg (n i z) : 0 ≤ g n i z := le_min (by positivity) (hf _ _)
  have bg (n i) : UniformBound (g n i) := by
    refine ⟨(n:ℝ),by positivity,fun z => ?_⟩
    rw [abs_of_nonneg (hg n i z)]
    exact min_le_left _ _
  have hlu (n) : (∫ z, frameIntegrandC B (g n) z ∂complexRows κ) ≤ frameMajorantC B f :=
    (bounded_frame_complex ho (mg n) (hg n) (bg n)).trans
      (frameMajorantC_mono (hg n) (fun _ _ => min_le_right _ _)
        (fun i => (mg _ i).measurable) hi)
  have hv (z : κ → ℂ) : Tendsto (fun n => frameIntegrandC B (g n) z)
      atTop (𝓝 (frameIntegrandC B f z)) := by
    apply tendsto_finsetProd (f := fun i n => g n i (complexColumn B z i)^leverage B i)
    intro i _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (f i (complexColumn B z i)))] with n hn
    simp only [g,min_eq_right hn]
  exact integral_le_via_fatou (u := fun n => frameIntegrandC B (g n)) (b := fun _ => frameMajorantC B f)
    (frameIntegrandC_cont B hc).measurable (frameIntegrandC_nonneg B hf)
    (fun n => (frameIntegrandC_bound B (bg n) (hg n)).integrable (frameIntegrandC_cont B (mg n)).measurable)
    (fun n => frameIntegrandC_nonneg B (hg n)) hv hlu tendsto_const_nhds

end
end V8.RealModel
