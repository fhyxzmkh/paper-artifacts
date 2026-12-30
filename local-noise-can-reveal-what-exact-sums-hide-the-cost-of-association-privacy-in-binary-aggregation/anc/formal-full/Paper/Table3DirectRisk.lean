import Paper.Table3Verified
import Paper.DirectInversion

set_option autoImplicit false

namespace Paper

/-- The original direct decoder attains the stated variance on the certified mask. -/
theorem exactTable3_witness_directInversion (i : Fin 5) :
    let r := exactTable3 i
    let g : ℝ := 6 / (r.columns : ℝ)
    ∃ q : MaskLaw r.columns,
      PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => g) ∧
      (∀ u, q.density u ∈ Set.Icc (1/7 : ℝ) 7) ∧
      (∀ I : Finset (Fin r.columns), I.card ≤ r.order → q.moment I = g^I.card) ∧
      Dfb q r.users ≤ ((2 : ℝ)^r.feedbackBits)⁻¹ ∧
      let d := coordinateAsJoint (fun _ => ScalarRisk.invertGain r.users g)
      worstLoss q.channel d = (exactTableVariance r : ℝ) ∧
        worstLoss q.channel d ≤ (r.maskUpper : ℝ) := by
  let r := exactTable3 i
  let g : ℝ := 6 / (r.columns : ℝ)
  obtain ⟨⟨q, hPriv, hCal, hBox, hMom, hFb, _, _⟩, _⟩ := exactTable3_verified i
  have hn : 0 < r.users := by fin_cases i <;> decide
  have hT : 0 < r.columns := by fin_cases i <;> decide
  let _ : Nonempty (Fin r.columns) := ⟨⟨0, hT⟩⟩
  have hg : g ≠ 0 := by unfold g; positivity
  have hLoss := invertGain_worstLoss_uniform (n := r.users) q.channel hn hg hCal
  have hVar : (1-g^2)/(4*(r.users : ℝ)*g^2) = (exactTableVariance r : ℝ) := by
    fin_cases i <;> norm_num [g, r, exactTable3, exactTableVariance]
  have hUpper : (exactTableVariance r : ℝ) ≤ (r.maskUpper : ℝ) := by
    exact_mod_cast (exactTable3_outward_risk_arithmetic i).1
  have hExact := hLoss.trans hVar
  exact ⟨q, hPriv, hCal, hBox, hMom, hFb, hExact, hExact.le.trans hUpper⟩

end Paper
