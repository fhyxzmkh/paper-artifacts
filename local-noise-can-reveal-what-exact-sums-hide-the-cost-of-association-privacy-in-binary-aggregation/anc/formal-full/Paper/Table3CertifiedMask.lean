import Paper.Table3Residual

set_option autoImplicit false

namespace Paper

/-- Table 3 repaired mask, with the measured moments and a certified residual bound. -/
def Table3Repair (T h A D : ℕ) (corrections : List (ℕ × ℤ)) : Prop :=
  ∃ q : MaskLaw T, PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => 6 / (T : ℝ)) ∧
    (∀ u, q.density u = table3CorrectedDensity T h corrections (layerIndex u)) ∧
    (∀ I : Finset (Fin T), I.card ≤ h → q.moment I = (6 / (T : ℝ))^I.card) ∧
    ∀ hμ : (∀ _ : Fin T, 0 ≤ 6 / (T : ℝ) ∧ 6 / (T : ℝ) ≤ 1),
      uniformMean (fun u => (q.density u - (productMask (fun _ => 6 / (T : ℝ)) hμ).density u)^2) ≤
        (A : ℝ) / D

theorem table3Repair_of_check {T h KN KD A D : ℕ} {corrections : List (ℕ × ℤ)}
    (hT : 6 ≤ T) (hh : 1 ≤ h)
    (hBounds : table3NodeBoundsCheck T h corrections = true)
    (hMom : table3MomentCheck T h corrections = true)
    (hKD : 0 < KD) (hAD : 0 < D)
    (hK : (7 : ℝ) ≤ (KN : ℝ) / KD)
    (hP : (1 + 6 / (T : ℝ))^T ≤ (KN : ℝ) / KD + 1/7)
    (hNum : (KN : ℤ) * D * table3ResidualL1Numer T h corrections ≤
      (A : ℤ) * KD * (7 * (table3DensityScale T h : ℤ) * 2^T)) :
    Table3Repair T h A D corrections := by
  obtain ⟨q, hq, hDensity, hMoments⟩ := table3_repair_mask_moments hT hBounds hMom
  have hT' : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hCal : Calibrated q.channel (fun _ => 6 / (T : ℝ)) := (q.channel_calibrated_iff _).2 fun t =>
    ⟨by positivity, by
      have ht := hMoments {t} (by simpa using hh)
      simpa [MaskLaw.gain, MaskLaw.moment] using ht⟩
  exact ⟨q, hq, hCal, hDensity, hMoments,
    fun hμ => table3_residual_L2_le hT hDensity hBounds hμ hKD hAD hK hP hNum⟩

end Paper
