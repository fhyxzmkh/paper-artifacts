import V8Math.BatchEntropy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {S I : Type} [MeasurableSpace S] [Fintype I] {n l : ℕ} {v : NNReal}
    {ρ s τ r b : ℝ} {g : ℝ → ℝ}


def smoothedObservation (v : NNReal) (μ s : ℝ) (g : ℝ → ℝ) :=
  ((gaussianReal 0 v).prod standardG).map (fun p => μ+√(1-s^2)*(p.1+g p.1)+s*p.2)

theorem smoothedObservation_eq (v : NNReal) (μ s : ℝ) (g : ℝ → ℝ) :
    smoothedObservation v μ s g = smoothLaw (gaussianReal 0 v) μ (√(1-s^2)) s g := by
  unfold smoothedObservation smoothLaw
  congr 1
  funext x
  unfold smoothReport
  ring

theorem mean_displacement (hi : Integrable (fun w => w+g w) (gaussianReal 0 v))
    (hz : (∫ w, w+g w ∂gaussianReal 0 v) = 0) :
    (∫ w, g w ∂gaussianReal 0 v) = 0 := by
  have hm : MemLp (fun x => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' _ (by norm_num)
  have he : (fun w => (w+g w)-w) = g := funext fun w => add_sub_cancel_left w (g w)
  have hh := integral_sub hi (hm.integrable (by norm_num))
  rw [he,hz,integral_id_gaussianReal,sub_zero] at hh
  exact hh

/-- Batched Gaussian comparison (adaptive) in the notation of the paper.
    C = 614500. The inequality also allows variances above one, and
    the two second moments in the minimum can independently be infinite. -/
theorem paper_adapt {batches : ℕ} (d : LinearPolicy I n S) (P : Measure S)
    [IsProbabilityMeasure P] (μ : ℝ) (hv : 1/2 ≤ (v:ℝ)) (hs : 0 < s) (hu : s ≤ 1/2)
    (hb : 1 ≤ batches) (hd : d.InBatches (batches-1)) (mg : Measurable g)
    (hi : Integrable (fun w => w+g w) (gaussianReal 0 v))
    (hz : (∫ w, w+g w ∂gaussianReal 0 v) = 0) :
    klDiv (d.iidLaw P (smoothedObservation v μ s 0))
      (d.iidLaw P (smoothedObservation v μ s g)) ≤
    ENNReal.ofReal (614500/s^2) *
      min (Fintype.card I * ∫⁻ w, ENNReal.ofReal (g w^2) ∂gaussianReal 0 v)
        (n * ∫⁻ w, ENNReal.ofReal (g w^2*roundWeight (batches-1) (2+|w|)) ∂gaussianReal 0 v) := by
  have hr : √(1-s^2)^2 ≤ 1 := by rw [Real.sq_sqrt (by nlinarith)];nlinarith
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : batches ≠ 0)
  rw [smoothedObservation_eq,smoothedObservation_eq]
  exact hd.entropy P μ hs hr hv mg (mean_displacement hi hz)

theorem paper_adapt_map {batches : ℕ} (d : LinearPolicy I n S) (P : Measure S)
    [IsProbabilityMeasure P] (μ : ℝ) (hv : 1/2 ≤ (v:ℝ)) (hs : 0 < s) (hu : s ≤ 1/2)
    (hb : 1 ≤ batches) (hd : d.InBatches (batches-1)) (mg : Measurable g)
    (hi : Integrable (fun w => w+g w) (gaussianReal 0 v))
    (hz : (∫ w, w+g w ∂gaussianReal 0 v) = 0)
    {Y : Type} [MeasurableSpace Y] {T : S × (Fin n → ℝ) → Y} (mt : Measurable T) :
    klDiv ((d.iidLaw P (smoothedObservation v μ s 0)).map T)
      ((d.iidLaw P (smoothedObservation v μ s g)).map T) ≤
    adaptiveCost n (Fintype.card I) (batches-1) v s g := by
  have hp {f : ℝ → ℝ} (mf : Measurable f) : IsProbabilityMeasure (smoothedObservation v μ s f) := by
    rw [smoothedObservation_eq]
    exact smoothLaw_prob _ _ _ _ mf
  let _ := hp (f := 0) measurable_const
  let _ := hp mg
  let _ := d.iidLaw_prob P (smoothedObservation v μ s 0)
  let _ := d.iidLaw_prob P (smoothedObservation v μ s g)
  exact (klDiv_map_le _ _ mt).trans (paper_adapt d P μ hv hs hu hb hd mg hi hz)

end
end V8.RealModel
