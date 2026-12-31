import V8Math.SmoothKL
import V8Math.LatentRotation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section


variable {I : Type} [Fintype I] {v : NNReal} {ρ s r b τ : ℝ}

variable {S : Type} [MeasurableSpace S] {n : ℕ} {f : ℝ → ℝ}
abbrev DoubleRow (I : Type) := (I → ℝ) × (I → ℝ)

def latentVector (v : NNReal) (r b : ℝ) (p : DoubleRow I) : I → ℝ :=
  fun i => √(v:ℝ)*latentCoord i r b p

def onReference (a : S) (v : NNReal) (r b : ℝ) (p : DoubleRow I) :=
  ((a,latentVector v r b p),(pairChange v r b p).2)

def unrollReference (v : NNReal) (r b : ℝ) (p : S × DoubleRow I) :=
  onReference p.1 v r b p.2

theorem unrollReference_law (I : Type) [Fintype I] (P : Measure S) [IsProbabilityMeasure P]
    (v : NNReal) (hrb : r^2+b^2=1) :
    MeasurePreserving (unrollReference v r b) (P.prod (PairReference I))
      ((P.prod (Measure.pi fun _ : I => gaussianReal 0 v)).prod (gaussianRows I)) :=
  (measurePreserving_prodAssoc P (Measure.pi fun _ : I => gaussianReal 0 v)
    (gaussianRows I)).symm.comp ((MeasurePreserving.id P).prod (pairChange_law I v hrb))

theorem latentVector_law (I : Type) [Fintype I] (v : NNReal) (hrb : r^2+b^2=1) :
    MeasurePreserving (latentVector v r b) (PairReference I)
      (Measure.pi fun _ : I => gaussianReal 0 v) :=
  measurePreserving_fst.comp (pairChange_law I v hrb)

def referenceData (μ τ : ℝ) (x : I → ℝ) := fun i => μ+τ*x i

omit [Fintype I] in
theorem referenceData_meas (μ τ : ℝ) : Measurable (referenceData (I := I) μ τ) := by
  unfold referenceData;fun_prop

omit [Fintype I] [MeasurableSpace S] in
theorem ReferenceAxes.input (h : ReferenceAxes v ρ s τ r b) (a : S) (μ : ℝ) (p : DoubleRow I) :
    noisyInput Prod.fst (inputLocation μ ρ) s (onReference a v r b p) =
      (a,referenceData μ τ p.1) :=
  Prod.ext rfl (funext (h.collapse p μ))

def referenceEnergy (B : (I → ℝ) → Fin n → I → ℝ) (v : NNReal) (r b : ℝ)
    (f : ℝ → ℝ) (p : DoubleRow I) :=
  vectorEnergy (pathProjection (B p.1) (f ∘ latentVector v r b p))

namespace LinearPolicy

def referenceRows (d : LinearPolicy I n S) (a : S) (μ τ : ℝ) (x : I → ℝ) :=
  d.realized (a,referenceData μ τ x)

theorem reference_causal (d : LinearPolicy I n S) (a : S) (μ τ : ℝ) :
    AdaptiveRows (d.referenceRows a μ τ) :=
  (d.adaptive a).affine (fun _ => μ) τ

def atLatent (d : LinearPolicy I n S) (μ ρ s : ℝ)
    (f : ℝ → ℝ) (p : (S × (I → ℝ)) × (I → ℝ)) :=
  vectorEnergy (pathProjection (d.realized (noisyInput Prod.fst (inputLocation μ ρ) s p))
    (shiftSample f p.1))

theorem atLatent_meas (d : LinearPolicy I n S) (μ ρ s : ℝ) (mf : Measurable f) :
    Measurable (d.atLatent μ ρ s f) :=
  vectorEnergy_meas.comp (effectiveShift_meas
    (d.realized_meas.comp (noisyInput_meas measurable_fst (inputLocation_meas _ _) _))
    (shiftSample_meas mf))

theorem atLatent_int (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (μ ρ s : ℝ) (mf : Measurable f) (hf : MemLp f 2 (gaussianReal 0 v)) :
    Integrable (d.atLatent μ ρ s f)
      ((P.prod (Measure.pi fun _ : I => gaussianReal 0 v)).prod (gaussianRows I)) :=
  effectiveEnergy_int
    (d.realized_meas.comp (noisyInput_meas measurable_fst (inputLocation_meas _ _) _))
    (shiftSample_meas mf) ((coordEnergy_int hf I).comp_snd P)

theorem standard_cost (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P] (μ : ℝ)
    (h : ReferenceAxes v ρ s τ r b) (mf : Measurable f) (hf : MemLp f 2 (gaussianReal 0 v)) :
    Integrable (fun a => ∫ p, referenceEnergy (d.referenceRows a μ τ) v r b f p ∂PairReference I) P ∧
    d.smoothCost P (gaussianReal 0 v) μ ρ s f =
      ∫ a, ∫ p, referenceEnergy (d.referenceRows a μ τ) v r b f p ∂PairReference I ∂P := by
  have hp := unrollReference_law I P v h.unit
  have hi := hp.integrable_comp_of_integrable (d.atLatent_int P μ ρ s mf hf)
  have he : d.atLatent μ ρ s f ∘ unrollReference v r b =
      fun p => referenceEnergy (d.referenceRows p.1 μ τ) v r b f p.2 := by
    funext p
    dsimp only [Function.comp_apply,atLatent,unrollReference]
    rw [h.input]
    rfl
  refine ⟨?_,(preserved_integral hp (d.atLatent_meas μ ρ s mf)).trans
    ((integral_prod _ hi).trans ?_)⟩
  · rw [he] at hi
    exact hi.integral_prod_left
  · rw [he]

end LinearPolicy

end
end V8.RealModel
