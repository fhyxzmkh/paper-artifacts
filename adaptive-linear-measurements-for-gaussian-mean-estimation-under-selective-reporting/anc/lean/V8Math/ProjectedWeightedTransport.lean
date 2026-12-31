import V8Math.ProjectedWeightedBlocks

open Real MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 190000

namespace V8.RealModel
noncomputable section

/-- Transport the weighted centered-product identities through an exact product
decomposition of the sampling space. -/
theorem projected_weighted_prod_transport {Ω A B : Type}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : Ω ≃ᵐ A × B) (he : MeasurePreserving e P (μ.prod ν))
    {xA : Ω → A} {xB : Ω → B} (hE : ∀ x, e x = (xA x,xB x))
    {W C : A → ℝ} {R : B → ℝ}
    (hW : Integrable W μ) (hWC : Integrable (fun x => W x*C x) μ)
    (hWC₂ : Integrable (fun x => W x*C x^2) μ) (hR : MemLp R 2 ν)
    (hR₀ : (∫ y, R y ∂ν) = 0) :
    (∫ x, W (xA x) ∂P) = (∫ y, W y ∂μ) ∧
    (∫ x, (C (xA x)+R (xB x))*W (xA x) ∂P) = (∫ y, W y*C y ∂μ) ∧
    (∫ x, (C (xA x)+R (xB x))^2*W (xA x) ∂P) =
      (∫ y, W y*C y^2 ∂μ)+(∫ y, W y ∂μ)*(∫ y, R y^2 ∂ν) ∧
    Integrable (fun x => W (xA x)) P ∧
    Integrable (fun x => (C (xA x)+R (xB x))^2*W (xA x)) P := by
  have hp (F : A × B → ℝ) : (∫ x, F (xA x,xB x) ∂P) = ∫ u, F u ∂μ.prod ν := by
    simpa only [hE] using he.integral_comp' F
  have hpi (F : A × B → ℝ) (hf : Integrable F (μ.prod ν)) :
      Integrable (fun x => F (xA x,xB x)) P := by
    have hfun : F ∘ e = fun x => F (xA x,xB x) := funext fun x => congrArg F (hE x)
    rw [← hfun]
    exact he.integrable_comp_of_integrable hf
  let F₀ (u : A × B) := W u.1
  let F₁ (u : A × B) := (C u.1+R u.2)*W u.1
  let F₂ (u : A × B) := (C u.1+R u.2)^2*W u.1
  have hf₀ : (∫ u, F₀ u ∂μ.prod ν) = ∫ y, W y ∂μ := by
    simpa only [F₀,mul_one,integral_const,probReal_univ,one_smul] using
      (integral_prod_mul (μ := μ) (ν := ν) W (fun _ => 1))
  have hRi : Integrable R ν := hR.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hf₁ : (∫ u, F₁ u ∂μ.prod ν) = ∫ y, W y*C y ∂μ :=
    projected_weighted_prod_first hW hWC hRi hR₀
  obtain ⟨hf₂,hif₂⟩ := projected_weighted_prod_second hW hWC hWC₂ hR hR₀
  exact ⟨(hp F₀).trans hf₀,(hp F₁).trans hf₁,(hp F₂).trans hf₂,
    hpi F₀ (hW.comp_fst ν),hpi F₂ hif₂⟩

end
end V8.RealModel
