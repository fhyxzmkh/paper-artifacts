import V8Math.SignalDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι : Type} [Fintype ι]

def sampleLikelihood (t : ℝ) (y : ι → ℝ) := ∏ i, signalLikelihood t (y i)

theorem sampleLikelihood_meas (t : ℝ) : Measurable (sampleLikelihood (ι := ι) t) := by
  apply Finset.measurable_prod
  intro i _
  exact (signalLikelihood_meas t).comp (measurable_pi_apply i)

theorem sampleLikelihood_nonneg {t : ℝ} (ht : |t| ≤ 1) (y : ι → ℝ) :
    0 ≤ sampleLikelihood t y := Finset.prod_nonneg fun _ _ => signalLikelihood_nonneg ht _

theorem sampleLikelihood_lp (ι : Type) [Fintype ι] (t : ℝ) :
    MemLp (sampleLikelihood t) 2 (gaussianRows ι) := by
  apply (memLp_two_iff_integrable_sq (sampleLikelihood_meas t).aestronglyMeasurable).mpr
  simp only [sampleLikelihood,← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun _ y => signalLikelihood t y ^2)
    (μ := fun _ : ι => standardG) fun _ => (signalLikelihood_lp t).integrable_sq

theorem signSample_density (ι : Type) [Fintype ι] {t : ℝ} (ht : |t| ≤ 1) :
    signSample ι t = (gaussianRows ι).withDensity (fun y => ENNReal.ofReal (sampleLikelihood t y)) := by
  let _ := (signSignal_inBand ht le_rfl).1
  apply Measure.pi_eq
  intro s hs
  have hi := ((sampleLikelihood_lp ι t).integrable (by norm_num)).restrict
    (s := Set.pi Set.univ s)
  have h0 := (signalLikelihood_lp t).integrable (by norm_num)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (sampleLikelihood_nonneg ht))]
  have e (i : ι) : signSignal t (s i) =
      ENNReal.ofReal (∫ y in s i, signalLikelihood t y ∂standardG) := by
    rw [signSignal_density,withDensity_apply _ (hs i),
      ← ofReal_integral_eq_lintegral_ofReal h0.restrict (ae_of_all _ (signalLikelihood_nonneg ht))]
  simp_rw [e]
  rw [gaussianRows,Measure.restrict_pi_pi]
  unfold sampleLikelihood
  rw [integral_fintype_prod_eq_prod (fun _ : ι => signalLikelihood t),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (signalLikelihood_nonneg ht))]

def inputLikelihood (t : ℝ) (r : (ι → ℝ) × ℝ) := sampleLikelihood t r.1

theorem signInput_density (ι : Type) [Fintype ι] {t : ℝ} (ht : |t| ≤ 1) :
    signInput ι t = (signInput ι 0).withDensity (fun r => ENNReal.ofReal (inputLikelihood t r)) := by
  rw [signInput_zero,signInput,signSample_density ι ht,
    prod_withDensity_left (sampleLikelihood_meas t).ennreal_ofReal]
  rfl

theorem inputLikelihood_lp (ι : Type) [Fintype ι] (t : ℝ) :
    MemLp (inputLikelihood t) 2 (signInput ι 0) := by
  rw [signInput_zero]
  exact (sampleLikelihood_lp ι t).comp_measurePreserving measurePreserving_fst

end
end V8.RealModel
