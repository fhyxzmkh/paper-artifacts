import V8Math.DensityMarginal

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def gaussianRows (κ : Type) [Fintype κ] := Measure.pi (fun _ : κ => standardG)

instance gaussianRows_prob (κ : Type) [Fintype κ] :
    IsProbabilityMeasure (gaussianRows κ) := by unfold gaussianRows; infer_instance

def splitRow (κ : Type) : (Option κ → ℝ) ≃ᵐ (κ → ℝ) × ℝ :=
  MeasurableEquiv.piOptionEquivProd (fun _ => ℝ)

theorem joinRow_preserving (κ : Type) [Fintype κ] :
    MeasurePreserving (splitRow κ).symm ((gaussianRows κ).prod standardG)
      (gaussianRows (Option κ)) := by
  exact ⟨(splitRow κ).symm.measurable,Measure.pi_map_piOptionEquivProd (fun _ => standardG)⟩

theorem splitRow_preserving (κ : Type) [Fintype κ] :
    MeasurePreserving (splitRow κ) (gaussianRows (Option κ)) ((gaussianRows κ).prod standardG) :=
  MeasurePreserving.symm _ (joinRow_preserving κ)

def projectRows (B : κ → Option ι → ℝ) (r : (ι → ℝ) × ℝ) :=
  observeRows B (appendReal r.1 r.2)

omit [Fintype κ] in
theorem projectRows_meas (B : κ → Option ι → ℝ) : Measurable (projectRows B) := by
  apply Measurable.of_eval
  intro j
  apply Finset.measurable_sum
  intro i _
  apply Measurable.const_mul
  cases i with
  | none => exact measurable_snd
  | some i => exact (measurable_pi_apply i).comp measurable_fst

theorem jointRow_split (b : κ → ι → ℝ) :
    splitRow κ ∘ projectRows (jointRows b) = jointObservation b := by
  funext r
  apply Prod.ext
  · funext j
    rfl
  · rfl

theorem zRow_project (b : κ → ι → ℝ) :
    Prod.fst ∘ jointObservation b = projectRows (zRows b) := rfl

def scoreSum (r : (ι → ℝ) × ℝ) := ∑ i, (capBiasUnit*r.1 i - signStep (r.1 i))

/-- The projected score is specified by the defining integral identity of
    conditional expectation for every measurable observation event. -/
def IsProjectedScore (B : κ → Option ι → ℝ) (A : (κ → ℝ) → ℝ) : Prop :=
  Measurable A ∧ ∀ s : Set (κ → ℝ), MeasurableSet s →
    (∫ z in s, A z ∂gaussianRows κ) =
      ∫ r in projectRows B ⁻¹' s, scoreSum r ∂signInput ι 0

def reportTrace (B : κ → Option ι → ℝ) := ∑ i, leverage B (some i)

/-- The three bounds in capprojection.tex, using powers of the norms.
    The same score and the same input law are used throughout. -/
def ProjectionEstimates (B : κ → Option ι → ℝ) (x : ℝ) : Prop :=
  ∃ L₁ L₂ A : (κ → ℝ) → ℝ,
    ProjectedDensity (projectRows B) (signInput ι x) (gaussianRows κ) L₁ ∧
    ProjectedDensity (projectRows B) (signInput ι (-x)) (gaussianRows κ) L₂ ∧
    IsProjectedScore B A ∧
    MemLp L₁ 2 (gaussianRows κ) ∧ MemLp L₂ 2 (gaussianRows κ) ∧
    MemLp A 2 (gaussianRows κ) ∧ Integrable (fun z => A z^4) (gaussianRows κ) ∧
    (∫ z, (L₁ z - 1)^2 ∂gaussianRows κ) ≤ (1+capPert x)^(reportTrace B)-1 ∧
    (∫ z, (L₂ z - 1)^2 ∂gaussianRows κ) ≤ (1+capPert x)^(reportTrace B)-1 ∧
    (∫ z, (L₁ z - 1 - x*A z)^2 ∂gaussianRows κ) ≤ 64*x^4 ∧
    (∫ z, (L₂ z - 1 + x*A z)^2 ∂gaussianRows κ) ≤ 64*x^4 ∧
    (∫ z, A z^4 ∂gaussianRows κ) ≤ 81

def CapProjectionClaim : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (B : κ → Option ι → ℝ) (x : ℝ),
    OrthoRows B → (∀ i, leverage B (some i) ≤ 1/2) → reportTrace B ≤ 19 →
      0 < x → x ≤ 0.01 → ProjectionEstimates B x

end
end V8.RealModel
