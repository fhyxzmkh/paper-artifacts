import V8Math.GradientTest

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 280000
namespace V8.RealModel
noncomputable section

variable {κ : Type} [Fintype κ] {F : (κ → ℝ) → ℝ} {G : (κ → ℝ) → κ → ℝ}

omit [Fintype κ] in
theorem rowDifference_antiperiodic (he : ∀ x, F (-x) = F x)
    (r : RowPair κ) (t : ℝ) :
    rowDifference F (rotateRows (t+π/2) r) = -rowDifference F (rotateRows t r) := by
  simp only [rotateRows_shift,rowDifference,he]
  ring

/-- On the even subspace of the real Gaussian product the spectral gap is two.
    The proof here uses the angular Dirichlet inequality on two independent copies. -/
theorem even_gaussian_poincare (hc : Continuous F) (he : ∀ x, F (-x) = F x)
    (hf : MemLp F 2 (gaussianRows κ)) (hg : HasRowGradient F G) (cg : Continuous G)
    (hi : Integrable (rowEnergy G) (gaussianRows κ)) :
    (∫ x, F x ^ 2 ∂gaussianRows κ) - (∫ x, F x ∂gaussianRows κ)^2 ≤
      (∫ x, rowEnergy G x ∂gaussianRows κ)/2 := by
  obtain ⟨hu,eu⟩ := rowDifference_energy hf
  obtain ⟨hv,ev⟩ := pairedSlope_integral cg hi
  have cu : Continuous (fun r => rowDifference F r ^ 2) :=
    ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).pow 2
  have cv : Continuous (fun r => pairedSlope G r ^ 2) := (pairedSlope_cont cg).pow 2
  have hh (r : RowPair κ) : 4*angleMeanPair (fun w => rowDifference F w ^ 2) r ≤
      angleMeanPair (fun w => pairedSlope G w ^ 2) r := by
    have h0 : Continuous (fun t : ℝ => rotateRows t r) := by unfold rotateRows;fun_prop
    have h : Continuous (fun t => pairedSlope G (rotateRows t r)) :=
      (pairedSlope_cont cg).comp h0
    unfold angleMeanPair
    exact antiperiodic_energy (d := fun t => pairedSlope G (rotateRows t r)) (f := fun t => rowDifference F (rotateRows t r))
      (rowDifference_deriv hg r) h (rowDifference_antiperiodic he r)
  have h := angleMeanPair_compare cu cv hu hv hh
  linarith only [eu,ev,h]

end
end V8.RealModel
