import Readout12.Setup
import V8Math.BandOrigin

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace V8.RealModel.Readout12

noncomputable section

/-- This event is determined by the original sample, before any rounding. -/
def readoutGood (ν μ : ℝ) (x : Sample) : Prop :=
  |signedSamplePilot x-ν| ≤ 0.03 ∧
  (∀ j, |signedGroupContrast x j| ≤ 8) ∧
  |avg (signedSampleWeight x)| ≤ 0.12 ∧
  avg (fun j => signedSampleWeight x j ^ 2) ∈ Icc 0.09 0.31 ∧
  avg (fun j => (signedGroupTotal x j - √2*μ)^2) ≤ 2

private def groupAverage {k : ℕ} (x : Fin k → ℝ) : ℝ := (∑ j, x j)/k

private theorem goodAt_meas {n k : ℕ} (ν μ : ℝ) :
    MeasurableSet {x : SignedSite n k → ℝ |
      |signedSamplePilot x-ν| ≤ 0.03 ∧
      (∀ j, |signedGroupContrast x j| ≤ 8) ∧
      |groupAverage (signedSampleWeight x)| ≤ 0.12 ∧
      groupAverage (fun j => signedSampleWeight x j ^ 2) ∈ Icc 0.09 0.31 ∧
      groupAverage (fun j => (signedGroupTotal x j - √2*μ)^2) ≤ 2} := by
  let X := SignedSite n k → ℝ
  have hp : Measurable (fun x : X => signedSamplePilot x) := by
    unfold signedSamplePilot
    exact (Finset.measurable_sum _ fun i _ =>
      measurable_pi_apply (X := fun _ : SignedSite n k => ℝ) (Sum.inl i)).div_const _
  have hgroup (j : Fin k) :
      Measurable (fun x : X => fun i : Fin 4 => x (Sum.inr (j,i))) :=
    measurable_pi_iff.mpr fun i =>
      measurable_pi_apply (X := fun _ : SignedSite n k => ℝ) (Sum.inr (j,i))
  have hd (j : Fin k) : Measurable (fun x : X => signedGroupContrast x j) :=
    (rowRead_meas signedContrast4).comp (hgroup j)
  have hu (j : Fin k) : Measurable (fun x : X => signedGroupTotal x j) :=
    (rowRead_meas signedTotal2).comp (hgroup j)
  have hw (j : Fin k) : Measurable (fun x : X => signedSampleWeight x j) :=
    (signedWeight_meas 2 0.497).comp (hd j)
  have hv {f : Fin k → X → ℝ} (hf : ∀ j, Measurable (f j)) :
      Measurable (fun x => groupAverage (fun j => f j x)) := by
    unfold groupAverage
    exact (Finset.measurable_sum _ fun j _ => hf j).div_const _
  have habs : Measurable (fun y : ℝ => |y|) := continuous_abs.measurable
  have hD : MeasurableSet {x : X | ∀ j, |signedGroupContrast x j| ≤ 8} := by
    have he : {x : X | ∀ j, |signedGroupContrast x j| ≤ 8} =
        ⋂ j : Fin k, {x : X | |signedGroupContrast x j| ≤ 8} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
    rw [he]
    exact MeasurableSet.iInter (fun j => measurableSet_le (habs.comp (hd j)) measurable_const)
  have hP := measurableSet_le (habs.comp (hp.sub_const ν)) (measurable_const (a := (0.03:ℝ)))
  have hW := measurableSet_le (habs.comp (hv hw)) (measurable_const (a := (0.12:ℝ)))
  have hW₂ := (measurableSet_Icc (a := (0.09:ℝ)) (b := (0.31:ℝ))).preimage
    (hv (fun j => (hw j).pow_const (2:ℕ)))
  have hU := measurableSet_le (hv (fun j => ((hu j).sub_const (√2*μ)).pow_const (2:ℕ)))
    (measurable_const (a := (2:ℝ)))
  exact hP.inter (hD.inter (hW.inter (hW₂.inter hU)))

theorem readoutGood_meas (ν μ : ℝ) : MeasurableSet {x : Sample | readoutGood ν μ x} :=
  goodAt_meas (n := pilotCount) (k := groupCount) ν μ

/-- The true report-law mean used in the pilot tail bound. -/
theorem readout_mean_shift {μ : ℝ} {P : Measure ℝ} (hP : InBand μ epsilon P) :
    |(∫ y, y ∂P)-μ| < 0.012 := by
  let _ := hP.1
  have hε : epsilon ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num [epsilon]
  obtain ⟨h,hh,hm⟩ := hP.center_shape (by norm_num [epsilon]) hε.2
  let _ := hh.prob hε
  have hcenter : Integrable (fun y => y-μ) P :=
    hm.integrable_comp_of_integrable ((hh.lp hε).integrable (by norm_num))
  have hi : Integrable (fun y => y) P := by
    refine (hcenter.add (integrable_const μ)).congr (ae_of_all _ fun y => ?_)
    simp
  have he := (preserved_integral hm measurable_id').symm
  change (∫ y, y-μ ∂P) = (∫ y, y ∂shapeLaw epsilon h) at he
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, hh.mean hε] at he
  rw [he, abs_mul, abs_mul, abs_of_nonneg biasUnit_pos.le, abs_of_nonneg hε.1]
  have hn : 0 ≤ capBiasUnit*epsilon := mul_nonneg biasUnit_pos.le hε.1
  exact (mul_le_of_le_one_right hn hh.bias_bound).trans_lt
    ((mul_le_mul_of_nonneg_right signed_bias_numeric hε.1).trans_lt (by norm_num [epsilon]))

end

end V8.RealModel.Readout12
