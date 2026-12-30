import Paper.Table2IntegerVerification

set_option autoImplicit false

namespace Paper

theorem pairwise_layerMask_of_integer (d : Table2IntegerData)
    {bNum bDen rNum rDen : ℕ} {ε : ℝ}
    (hd : 0 < d.gainDenominator) (hs : 0 < d.scale)
    (hg : 0 < d.gainNumerator) (hg' : d.gainNumerator ≤ d.gainDenominator)
    (hbDen : 0 < bDen) (hrDen : 0 < rDen)
    (hBox : d.boxCheck bNum bDen rNum rDen = true)
    (hExp : (rNum : ℝ) / rDen ≤ Real.exp ε)
    (hMom : ∀ j : ℕ, j ≤ 2 → d.momentNumerator j = 0) :
    ∃ q : MaskLaw d.columns,
      (∀ u, q.density u = d.density (layerIndex u)) ∧
      (∀ I : Finset (Fin d.columns), I.card ≤ 2 → q.moment I = d.gain^I.card) ∧
      PureLDP q.channel ε ∧ Calibrated q.channel (fun _ => d.gain) := by
  have hb : 0 ≤ (bNum : ℝ) / bDen := by positivity
  have hd' : 0 < d.denominator := Nat.mul_pos hs (pow_pos hd _)
  have hB := d.box_of_check hbDen hrDen hd' hBox
  have hnonneg (i : Fin (d.columns+1)) : 0 ≤ d.density i := hb.trans (hB i).1
  have hμ : 0 < d.gain := div_pos (by exact_mod_cast hg) (by exact_mod_cast hd)
  have hμ' : d.gain ≤ 1 := (div_le_one (by exact_mod_cast hd)).2 (by exact_mod_cast hg')
  have hPow := fun j hj => d.powerMoments_of_check hd hs hg' (hMom j hj)
  have hnormalized : ∑ i : Fin (d.columns+1), (d.columns.choose i.val : ℝ) * d.density i =
      (2 : ℝ)^d.columns := by
    have h := hPow 0 (by decide)
    simp only [pow_zero, mul_one] at h
    exact h.trans (productLayerDensity_normalized d.columns d.gain)
  let q := layerMask d.density hnonneg hnormalized
  have hMq := layerMask_moment_eq_of_power_moments d.density d.gain
    ⟨hμ.le, hμ'⟩ hnonneg hnormalized hPow
  refine ⟨q, layerMask_density d.density hnonneg hnormalized, hMq, ?_, ?_⟩
  · exact layerMask_pureLDP_of_bounds d.density hnonneg hnormalized _
      (((rNum : ℝ) / rDen) * ((bNum : ℝ) / bDen)) ε
      (fun i => (hB i).1) (fun i => (hB i).2) (mul_le_mul_of_nonneg_right hExp hb)
  · refine (q.channel_calibrated_iff _).2 fun t => ⟨hμ, ?_⟩
    simpa only [MaskLaw.moment_singleton, Finset.card_singleton, pow_one] using
      hMq {t} (by simp)

end Paper
