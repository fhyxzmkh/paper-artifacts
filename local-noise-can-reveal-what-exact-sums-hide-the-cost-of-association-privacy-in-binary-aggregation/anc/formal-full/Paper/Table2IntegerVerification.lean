import Paper.Table2IntegerData

set_option autoImplicit false

namespace Paper

theorem exp_one_lower_for_table2 : (27182818284 / 10^10 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1 : ℝ)) 18
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem table2_epsilon_lower {k : ℕ} {R : ℝ}
    (hR : R ≤ (27182818284 / 10^10 : ℝ)^k) : R ≤ Real.exp (k : ℝ) := by
  rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_natCast_mul]
  exact hR.trans (pow_le_pow_left₀ (by norm_num) exp_one_lower_for_table2 k)

theorem table2_verified_of_integer_with_tolerance (d : Table2IntegerData) {m h bNum bDen rNum rDen eNum eDen bits : ℕ}
    {ε V δ : ℝ} (hT : 0 < d.columns) (hh : 1 ≤ h) (hd : 0 < d.gainDenominator) (hs : 0 < d.scale)
    (hg : 0 < d.gainNumerator) (hg' : d.gainNumerator ≤ d.gainDenominator)
    (hbNum : 0 < bNum) (hbDen : 0 < bDen) (hrDen : 0 < rDen) (heDen : 0 < eDen)
    (hb : (bNum : ℝ) / bDen < 1) (hμ : d.gain ≤ 1 - (bNum : ℝ) / bDen)
    (hBox : d.boxCheck bNum bDen rNum rDen = true)
    (hExp : (rNum : ℝ) / rDen ≤ Real.exp ε)
    (hMom : ∀ j : ℕ, j ≤ h → d.momentNumerator j = 0)
    (hRes : d.residualNumerator * eDen ≤
      (eNum : ℤ) * (d.denominator : ℤ)^2 * (2 : ℤ)^d.columns)
    (hBits : (bits : ℝ) * (25 / 36) ≤ (9 / 800) * m * ((bNum : ℝ) / bDen))
    (hδ₀ : 0 ≤ δ)
    (hδ : (((m+1 : ℕ) : ℝ)^2) * ((eNum : ℝ) / eDen) *
      (((2 : ℝ)^bits)⁻¹ + ((1 + 17 / 20 * m * ((bNum : ℝ) / bDen))⁻¹)^(h+1)) ≤ δ^2)
    (hR : (1 - d.gain^2) / (4 * ((m+1 : ℕ) : ℝ) * d.gain^2) ≤ V) :
    ∃ q : MaskLaw d.columns,
      (∀ u, q.density u = d.density (layerIndex u)) ∧
      (∀ I : Finset (Fin d.columns), I.card ≤ h → q.moment I = d.gain^I.card) ∧
      PureLDP q.channel ε ∧ Calibrated q.channel (fun _ => d.gain) ∧
      Dfb q (m+1) ≤ δ ∧
      jointRisk (m+1) q.channel ≤ V ∧ coordinateRisk (m+1) q.channel ≤ V := by
  have hbN : 0 < (bNum : ℝ) := by exact_mod_cast hbNum
  have hbD : 0 < (bDen : ℝ) := by exact_mod_cast hbDen
  have hgN : 0 < (d.gainNumerator : ℝ) := by exact_mod_cast hg
  have hgD : 0 < (d.gainDenominator : ℝ) := by exact_mod_cast hd
  have hD : 0 < d.denominator := Nat.mul_pos hs (pow_pos hd _)
  exact table2_layerMask_verified_with_tolerance hT hh d.density (div_pos hbN hbD) hb (div_pos hgN hgD) hμ
    (d.box_of_check hbDen hrDen hD hBox) le_rfl
    (mul_le_mul_of_nonneg_right hExp (div_nonneg hbN.le hbD.le))
    (fun j hj => d.powerMoments_of_check hd hs hg' (hMom j hj))
    (d.residualEnergy_of_check hd hs hg' heDen hRes) bits hBits hδ₀ hδ hR

theorem table2_verified_of_integer (d : Table2IntegerData) {m h bNum bDen rNum rDen eNum eDen bits : ℕ}
    {ε V : ℝ} (hT : 0 < d.columns) (hh : 1 ≤ h) (hd : 0 < d.gainDenominator) (hs : 0 < d.scale)
    (hg : 0 < d.gainNumerator) (hg' : d.gainNumerator ≤ d.gainDenominator)
    (hbNum : 0 < bNum) (hbDen : 0 < bDen) (hrDen : 0 < rDen) (heDen : 0 < eDen)
    (hb : (bNum : ℝ) / bDen < 1) (hμ : d.gain ≤ 1 - (bNum : ℝ) / bDen)
    (hBox : d.boxCheck bNum bDen rNum rDen = true)
    (hExp : (rNum : ℝ) / rDen ≤ Real.exp ε)
    (hMom : ∀ j : ℕ, j ≤ h → d.momentNumerator j = 0)
    (hRes : d.residualNumerator * eDen ≤
      (eNum : ℤ) * (d.denominator : ℤ)^2 * (2 : ℤ)^d.columns)
    (hBits : (bits : ℝ) * (25 / 36) ≤ (9 / 800) * m * ((bNum : ℝ) / bDen))
    (hδ : (((m+1 : ℕ) : ℝ)^2) * ((eNum : ℝ) / eDen) *
      (((2 : ℝ)^bits)⁻¹ + ((1 + 17 / 20 * m * ((bNum : ℝ) / bDen))⁻¹)^(h+1)) ≤ (((2 : ℝ)^40)⁻¹)^2)
    (hR : (1 - d.gain^2) / (4 * ((m+1 : ℕ) : ℝ) * d.gain^2) ≤ V) :
    ∃ q : MaskLaw d.columns,
      (∀ u, q.density u = d.density (layerIndex u)) ∧
      (∀ I : Finset (Fin d.columns), I.card ≤ h → q.moment I = d.gain^I.card) ∧
      PureLDP q.channel ε ∧ Calibrated q.channel (fun _ => d.gain) ∧
      Dfb q (m+1) ≤ ((2 : ℝ)^40)⁻¹ ∧
      jointRisk (m+1) q.channel ≤ V ∧ coordinateRisk (m+1) q.channel ≤ V := by
  exact table2_verified_of_integer_with_tolerance d hT hh hd hs hg hg' hbNum hbDen hrDen heDen
    hb hμ hBox hExp hMom hRes hBits (by positivity) hδ hR

end Paper
