import V8Math.PolicyKL
import V8Math.ListSimulation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {S I : Type} [MeasurableSpace S] [Fintype I] {n : ℕ}
    {P : Measure S} [IsProbabilityMeasure P] {q : Measure ℝ} [IsProbabilityMeasure q]
    {f : ℝ → ℝ}

def smoothReport (μ ρ s : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :=
  μ+ρ*p.1+ρ*f p.1+s*p.2

def smoothLaw (q : Measure ℝ) (μ ρ s : ℝ) (f : ℝ → ℝ) :=
  (q.prod standardG).map (smoothReport μ ρ s f)

def inputLocation (μ ρ : ℝ) (p : S × (I → ℝ)) : I → ℝ := fun i => μ+ρ*p.2 i
def shiftSample (f : ℝ → ℝ) (p : S × (I → ℝ)) := f ∘ p.2

omit [Fintype I] in
theorem inputLocation_meas (μ ρ : ℝ) :
    Measurable (inputLocation (S := S) (I := I) μ ρ) := by
  unfold inputLocation;fun_prop

omit [Fintype I] in
theorem shiftSample_meas (mf : Measurable f) :
    Measurable (shiftSample (S := S) (I := I) f) := by
  apply Measurable.of_eval
  exact fun i => mf.comp ((measurable_pi_apply i).comp measurable_snd)

theorem smoothReport_meas (μ ρ s : ℝ) (mf : Measurable f) :
    Measurable (smoothReport μ ρ s f) := by
  unfold smoothReport;fun_prop

theorem smoothLaw_prob (q : Measure ℝ) [IsProbabilityMeasure q] (μ ρ s : ℝ) (mf : Measurable f) :
    IsProbabilityMeasure (smoothLaw q μ ρ s f) :=
  (Measure.isProbabilityMeasure_map_iff (smoothReport_meas μ ρ s mf).aemeasurable).mpr inferInstance

theorem smoothSample (P : Measure S) [IsProbabilityMeasure P]
    (q : Measure ℝ) [IsProbabilityMeasure q] (μ ρ s : ℝ) (mf : Measurable f) :
    MeasurePreserving (noisyInput Prod.fst (fun t => inputLocation μ ρ t+ρ • shiftSample f t) s)
      ((P.prod (Measure.pi fun _ : I => q)).prod (gaussianRows I))
      (P.prod (Measure.pi fun _ : I => smoothLaw q μ ρ s f)) := by
  let _ := smoothLaw_prob q μ ρ s mf
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => q) (fun _ => standardG)
  have hr := measurePreserving_pi (fun _ : I => q.prod standardG) (fun _ => smoothLaw q μ ρ s f)
    (f := fun _ => smoothReport μ ρ s f) (fun _ => ⟨smoothReport_meas μ ρ s mf,rfl⟩)
  exact ((MeasurePreserving.id P).prod (hr.comp h.symm)).comp
    (measurePreserving_prodAssoc P (Measure.pi fun _ : I => q) (gaussianRows I))

namespace LinearPolicy

def iidLaw (d : LinearPolicy I n S) (P : Measure S) (q : Measure ℝ) :=
  (P.prod (Measure.pi fun _ : I => q)).map d.transcript

theorem smooth_law (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (q : Measure ℝ) [IsProbabilityMeasure q] (μ ρ s : ℝ) (mf : Measurable f) :
    d.iidLaw P (smoothLaw q μ ρ s f) = d.noisyLaw (P.prod (Measure.pi fun _ : I => q))
      Prod.fst (fun t => inputLocation μ ρ t+ρ • shiftSample f t) s :=
  map_before_preserving (smoothSample P q μ ρ s mf) d.transcript_meas

theorem baseline_law (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (q : Measure ℝ) [IsProbabilityMeasure q] (μ ρ s : ℝ) :
    d.iidLaw P (smoothLaw q μ ρ s 0) = d.noisyLaw (P.prod (Measure.pi fun _ : I => q))
      Prod.fst (inputLocation μ ρ) s := by
  have h0 : ∀ t : S × (I → ℝ), shiftSample (0 : ℝ → ℝ) t = 0 := fun _ => rfl
  rw [d.smooth_law P q μ ρ s (show Measurable (0 : ℝ → ℝ) from measurable_const)]
  simp_rw [h0,smul_zero,add_zero]

end LinearPolicy

end
end V8.RealModel
