import V8Math.SmoothTranscript
import V8Math.FixedProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {S I : Type} [MeasurableSpace S] [Fintype I] {n : ℕ}
    {P : Measure S} [IsProbabilityMeasure P] {q : Measure ℝ} [IsProbabilityMeasure q]
    {f : ℝ → ℝ}

namespace LinearPolicy

def smoothCost (d : LinearPolicy I n S) (P : Measure S) (q : Measure ℝ)
    (μ ρ s : ℝ) (f : ℝ → ℝ) :=
  d.policyCost (P.prod (Measure.pi fun _ : I => q))
    Prod.fst (inputLocation μ ρ) (shiftSample f) s

theorem smooth_kl (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (μ ρ : ℝ) {s : ℝ} (hs : 0 < s) (mf : Measurable f) (hf : MemLp f 2 q) :
    klDiv (d.iidLaw P (smoothLaw q μ ρ s 0)) (d.iidLaw P (smoothLaw q μ ρ s f)) ≤
      ENNReal.ofReal (ρ^2/(2*s^2)*d.smoothCost P q μ ρ s f) := by
  rw [d.baseline_law,d.smooth_law _ _ _ _ _ mf]
  exact d.reverse_kl measurable_fst (inputLocation_meas _ _) (shiftSample_meas mf)
    ((coordEnergy_int hf I).comp_snd P) ρ hs

theorem smooth_contract (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (μ ρ s : ℝ) (mf : Measurable f) (hf : MemLp f 2 q) :
    d.smoothCost P q μ ρ s f ≤ Fintype.card I * ∫ x, f x^2 ∂q := by
  have hi := (coordEnergy_int hf I).comp_snd P
  refine (d.cost_contract measurable_fst (inputLocation_meas μ ρ) (shiftSample_meas mf)
    hi s).trans_eq ?_
  change (∫ t, vectorEnergy (f ∘ t.2) ∂P.prod (Measure.pi fun _ : I => q)) = _
  rw [integral_prod _ hi]
  simp only [coordEnergy_eq mf hf,integral_const,probReal_univ,one_smul]

theorem smooth_KL_total (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (μ ρ : ℝ) {s : ℝ} (hs : 0 < s) (mf : Measurable f) (hf : MemLp f 2 q) :
    klDiv (d.iidLaw P (smoothLaw q μ ρ s 0)) (d.iidLaw P (smoothLaw q μ ρ s f)) ≤
      ENNReal.ofReal (ρ^2/(2*s^2)*(Fintype.card I * ∫ x, f x^2 ∂q)) :=
  (d.smooth_kl P μ ρ hs mf hf).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (d.smooth_contract P μ ρ s mf hf) (by positivity)))

/-- Randomized fixed designs with possibly redundant or zero rows. -/
theorem smooth_fixed (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (h : ∀ a x, d.rows (a,x) = d.rows (a,0)) (μ ρ s : ℝ)
    (mf : Measurable f) (hf : MemLp f 2 q) (hz : (∫ x, f x ∂q) = 0) :
    d.smoothCost P q μ ρ s f ≤ n * ∫ x, f x^2 ∂q := by
  have hi := (coordEnergy_int hf I).comp_snd P
  have mb : Measurable (fun p : S × (I → ℝ) => d.rows (p.1,0)) :=
    d.measurable.comp (measurable_fst.prodMk measurable_const)
  have hm : Measurable (fun p : S × (I → ℝ) =>
      vectorEnergy (pathProjection (d.rows (p.1,0)) (f ∘ p.2))) :=
    vectorEnergy_meas.comp (pathProjection_meas.comp (mb.prodMk (shiftSample_meas mf)))
  have he : Integrable (fun p : S × (I → ℝ) =>
      vectorEnergy (pathProjection (d.rows (p.1,0)) (f ∘ p.2))) (P.prod (Measure.pi fun _ : I => q)) :=
    hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun p =>
      (Real.norm_of_nonneg (vectorEnergy_nonneg _)).trans_le (pathProjection_contract _ _))
  have ex (p : (S × (I → ℝ)) × (I → ℝ)) :
      d.realized (noisyInput Prod.fst (inputLocation μ ρ) s p) = d.rows (p.1.1,0) := h _ _
  unfold smoothCost policyCost
  simp_rw [ex,shiftSample]
  rw [← preserved_integral measurePreserving_fst hm,integral_prod _ he]
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono he.integral_prod_left (integrable_const _)
      (fun a => fixed_projection (d.rows (a,0)) mf hf hz)

theorem smooth_KL_fixed (d : LinearPolicy I n S) (P : Measure S) [IsProbabilityMeasure P]
    (h : ∀ a x, d.rows (a,x) = d.rows (a,0)) (μ ρ : ℝ)
    {s : ℝ} (hs : 0 < s) (mf : Measurable f) (hf : MemLp f 2 q)
    (hz : (∫ x, f x ∂q) = 0) :
    klDiv (d.iidLaw P (smoothLaw q μ ρ s 0)) (d.iidLaw P (smoothLaw q μ ρ s f)) ≤
      ENNReal.ofReal (ρ^2/(2*s^2)*(n * ∫ x, f x^2 ∂q)) :=
  (d.smooth_kl P μ ρ hs mf hf).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (d.smooth_fixed P h μ ρ s mf hf hz) (by positivity)))

end LinearPolicy

end
end V8.RealModel
