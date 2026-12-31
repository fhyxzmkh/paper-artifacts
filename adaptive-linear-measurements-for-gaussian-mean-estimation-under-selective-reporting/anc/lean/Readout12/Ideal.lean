import Readout12.Setup
import V8Math.SignedRealRisk
import V8Math.SignedRanges

open MeasureTheory Real Set
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel.Readout12
noncomputable section

/-- The actual unquantized output before clipping and before the stopping test. -/
def ideal (x : Sample) : ℝ := signedIdeal normalizedGain x

theorem ideal_formula (x : Sample) :
    ideal x = signedSamplePilot x + gain * avg (fun j =>
      signedSampleWeight x j * (signedGroupTotal x j - √2 * signedSamplePilot x)) := by
  unfold ideal signedIdeal gain avg
  ring

theorem ideal_meas : Measurable ideal := by
  rw [show ideal = fun x : Sample => signedSamplePilot x + gain * avg (fun j =>
    signedSampleWeight x j * (signedGroupTotal x j - √2 * signedSamplePilot x)) from funext ideal_formula]
  unfold avg signedSamplePilot signedSampleWeight signedGroupContrast signedGroupTotal signedWeight rowRead
  fun_prop

private theorem ideal_risk_with_sizes {n k : ℕ} {μ : ℝ} {P : Measure ℝ}
    (hn : 0 < n) (hk : 2000 ≤ k) (hP : InBand μ epsilon P)
    (hns : 194 ≤ (n : ℝ) * epsilon^2) (hlam : (k : ℝ) * epsilon^2 = 0.65205) :
    let y := min (0.8 * ((k : ℝ) * epsilon^2)) 1
    let law : Measure (SignedSite n k → ℝ) := Measure.pi fun _ => P
    Integrable (fun x => (signedIdeal y x - μ)^2) law ∧
      (∫ x, (signedIdeal y x - μ)^2 ∂law) ≤ idealBound := by
  intro y law
  let _ := hP.1
  have he : epsilon ∈ Ioc (0 : ℝ) 0.015 := by norm_num [epsilon]
  have hwide : epsilon ∈ Icc (0 : ℝ) 1 := by norm_num [epsilon]
  obtain ⟨h, hh, hm⟩ := hP.center_shape he.1 hwide.2
  let _ := hh.prob hwide
  have hc := signed_inputs_preserving hm n k
  let F : SignedInputs n k → ℝ :=
    fun z => signedCenteredIdeal signedContrast4 signedTotal2 2 0.497 y z ^ 2
  have hf : Integrable F (signedInputLaw n k epsilon h) :=
    signed_centered_ideal_sq_integrable hh hwide signedContrast4 signedTotal2
      (d := (2 : ℝ)) (p := (0.497 : ℝ)) (by constructor <;> norm_num) y
  have hfun : (fun x : SignedSite n k → ℝ => (signedIdeal y x - μ)^2) = F ∘ signedInputs μ := by
    funext x
    change (signedIdeal y x - μ)^2 =
      signedCenteredIdeal signedContrast4 signedTotal2 2 0.497 y (signedInputs μ x)^2
    rw [signed_centered_ideal_eq hn μ x signedContrast4 signedTotal2 2 _ _
      signedContrast4_sum signed_absolute_two_rows.2.2, signed_ideal_with_adaptive]
  have hF : Measurable F :=
    (signed_centered_ideal_meas n k _ _ _ _ _).pow_const _
  rw [hfun]
  refine ⟨hc.integrable_comp_of_integrable hf,
    (preserved_integral hc hF).symm.le.trans ?_⟩
  have hold : (∫ z, F z ∂signedInputLaw n k epsilon h) ≤
      capSquare epsilon * (signedAdaptiveFactor ((k : ℝ) * epsilon^2) - 0.000001) :=
    signed_centered_adaptive_risk hn hk hh he hns
  rw [hlam] at hold
  refine hold.trans (le_trans ?_ signed_example_bounds.1.le)
  apply mul_le_mul_of_nonneg_left
  · exact sub_le_self _ (by norm_num)
  · unfold capSquare
    positivity

/-- The existing risk bound before the nonnegative stopping penalty is added. -/
theorem ideal_risk {μ : ℝ} {P : Measure ℝ} (hP : InBand μ epsilon P) :
    Integrable (fun x => (ideal x - μ)^2) (sampleLaw P) ∧
      (∫ x, (ideal x - μ)^2 ∂sampleLaw P) ≤ idealBound := by
  have hk : 2000 ≤ groupCount := by norm_num [groupCount]
  have hn : 0 < pilotCount := by norm_num [pilotCount, sampleSize, groupCount]
  have hns : 194 ≤ (pilotCount : ℝ) * epsilon^2 := by
    norm_num [pilotCount, sampleSize, groupCount, epsilon]
  have hlam : (groupCount : ℝ) * epsilon^2 = 0.65205 := by norm_num [groupCount, epsilon]
  have hy : min (0.8 * ((groupCount : ℝ) * epsilon^2)) 1 = normalizedGain := by
    unfold normalizedGain
    exact min_eq_left (by rw [hlam]; norm_num)
  have h := ideal_risk_with_sizes hn hk hP hns hlam
  dsimp only at h
  rw [hy] at h
  exact h

end
end V8.RealModel.Readout12
