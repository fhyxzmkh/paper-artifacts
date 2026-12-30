import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Distributions.Gaussian.Real

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false

namespace Paper

private theorem polar_radius_squared (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2
  calc
    _ = p.1 ^ 2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem radialMeasure_sector (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (B : Set ℝ) (hB : MeasurableSet B)
    (hBsub : B ⊆ Ioo (-Real.pi) Real.pi)
    (hAB : ∀ p ∈ polarCoord.target, polarCoord.symm p ∈ A ↔ p.2 ∈ B) :
    (volume.withDensity (fun z : ℝ × ℝ => g (z.1 ^ 2 + z.2 ^ 2))) A =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2)) * volume B := by
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_comp_polarCoord_symm]
  let f := fun r : ℝ => ENNReal.ofReal r * g (r ^ 2)
  let b := B.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have hmeasF : Measurable f := by unfold f; fun_prop
  have hmeasB : Measurable b := measurable_const.indicator hB
  calc
    _ = ∫⁻ p in polarCoord.target, f p.1 * b p.2 := by
      apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      by_cases h : p.2 ∈ B
      · simp only [f, b, smul_eq_mul, indicator_of_mem h, indicator_of_mem ((hAB p hp).2 h),
          polar_radius_squared, mul_one]
      · simp only [f, b, smul_eq_mul, indicator_of_notMem h, indicator_of_notMem ((hAB p hp).not.mpr h),
          mul_zero]
    _ = (∫⁻ r in Ioi (0 : ℝ), f r) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, b θ := by
      rw [polarCoord_target]
      change (∫⁻ p, f p.1 * b p.2 ∂((volume : Measure ℝ).prod volume).restrict
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) = _
      rw [← Measure.prod_restrict, lintegral_prod_mul hmeasF.aemeasurable hmeasB.aemeasurable]
    _ = _ := by
      rw [lintegral_indicator hB, Measure.restrict_restrict hB, inter_eq_left.mpr hBsub]
      simp only [f, lintegral_const, Measure.restrict_apply_univ, one_mul]

theorem radialProbability_sector (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (hProb : IsProbabilityMeasure (volume.withDensity (fun z : ℝ × ℝ => g (z.1 ^ 2 + z.2 ^ 2))))
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (B : Set ℝ) (hB : MeasurableSet B)
    (hBsub : B ⊆ Ioo (-Real.pi) Real.pi)
    (hAB : ∀ p ∈ polarCoord.target, polarCoord.symm p ∈ A ↔ p.2 ∈ B) :
    (volume.withDensity (fun z : ℝ × ℝ => g (z.1 ^ 2 + z.2 ^ 2))) A =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ * volume B := by
  let := hProb
  have hann := radialMeasure_sector g hg univ MeasurableSet.univ (Ioo (-Real.pi) Real.pi)
    measurableSet_Ioo Subset.rfl (fun p hp => ⟨fun _ => hp.2, fun _ => mem_univ _⟩)
  rw [measure_univ, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring] at hann
  have hπ0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by positivity
  have hπtop : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hI : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2)) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ := by
    calc
      _ = (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r ^ 2)) *
          (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi))⁻¹) := by
        rw [ENNReal.mul_inv_cancel hπ0 hπtop, mul_one]
      _ = _ := by rw [← mul_assoc, ← hann, one_mul]
  rw [radialMeasure_sector g hg A hA B hB hBsub hAB, hI]

end Paper
