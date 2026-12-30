import Paper.Table2IntegerData
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

set_option autoImplicit false

namespace Paper

/-- The matter to certify for a finite frontier channel: the same gain is obtained in each
coordinate, its moments agree through the designated order, and the privacy budget is four. -/
def FiniteFrontierCertificate (T h : ℕ) (g : ℝ) : Prop :=
  ∃ q : MaskLaw T, q.PermutationInvariant ∧ PureLDP q.channel 4 ∧
    Calibrated q.channel (fun _ => g) ∧
      ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = g^I.card

theorem finiteFrontier_of_integerMoments (d : Table2IntegerData) {h bNum bDen rNum rDen : ℕ}
    (hh : 1 ≤ h) (hd : 0 < d.gainDenominator) (hs : 0 < d.scale)
    (hg : 0 < d.gainNumerator) (hg' : d.gainNumerator ≤ d.gainDenominator)
    (hbNum : 0 < bNum) (hbDen : 0 < bDen) (hrDen : 0 < rDen)
    (hBox : d.boxCheck bNum bDen rNum rDen = true)
    (hExp : (rNum : ℝ) / rDen ≤ Real.exp 4)
    (hMom : ∀ j : Fin (h+1), d.momentNumerator j.val = 0) :
    FiniteFrontierCertificate d.columns h d.gain := by
  let f := d.density
  have hD : 0 < d.denominator := Nat.mul_pos hs (pow_pos hd _)
  have hbN : 0 < (bNum : ℝ) := by exact_mod_cast hbNum
  have hbD : 0 < (bDen : ℝ) := by exact_mod_cast hbDen
  have hgN : 0 < (d.gainNumerator : ℝ) := by exact_mod_cast hg
  have hgD : 0 < (d.gainDenominator : ℝ) := by exact_mod_cast hd
  have hbase : 0 < (bNum : ℝ) / bDen := div_pos hbN hbD
  have hgPos : 0 < d.gain := div_pos hgN hgD
  have hgMem : d.gain ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hgPos.le, (div_le_one hgD).2 (by exact_mod_cast hg')⟩
  have hRange i := d.box_of_check hbDen hrDen hD hBox i
  have hf (i : Fin (d.columns+1)) : 0 ≤ f i := hbase.le.trans (hRange i).1
  have hPower (j : ℕ) (hj : j ≤ h) :=
    d.powerMoments_of_check hd hs hg' (hMom ⟨j, Nat.lt_succ_of_le hj⟩)
  have hf₁ : ∑ i : Fin (d.columns+1), (d.columns.choose i.val : ℝ) * f i = (2 : ℝ)^d.columns := by
    simpa only [f, pow_zero, mul_one, productLayerDensity_normalized] using hPower 0 (Nat.zero_le _)
  let q := layerMask f hf hf₁
  have hSymm : q.PermutationInvariant := layerMask_permutationInvariant f hf hf₁
  have hMoments := layerMask_moment_eq_of_power_moments f d.gain hgMem hf hf₁ hPower
  have hPriv : PureLDP q.channel 4 := layerMask_pureLDP_of_bounds f hf hf₁
    ((bNum : ℝ) / bDen) (((rNum : ℝ) / rDen) * ((bNum : ℝ) / bDen)) 4
    (fun i => (hRange i).1) (fun i => (hRange i).2)
    (mul_le_mul_of_nonneg_right hExp hbase.le)
  have hCal : Calibrated q.channel (fun _ => d.gain) := (q.channel_calibrated_iff _).2 fun t => by
    refine ⟨hgPos, ?_⟩
    have ht := hMoments {t} (by simpa only [Finset.card_singleton] using hh)
    simpa only [MaskLaw.moment, MaskLaw.gain, walshChar_singleton, Finset.card_singleton, pow_one] using ht
  exact ⟨q, hSymm, hPriv, hCal, hMoments⟩

theorem frontier_expFour_lower :
    (2.71828182845904523534 : ℝ)^4 ≤ Real.exp 4 := by
  have he : Real.exp 4 = Real.exp 1 ^ 4 := by norm_num [← Real.exp_natCast_mul]
  rw [he]
  have h := (abs_sub_le_iff.mp Real.exp_one_near_20).2
  apply pow_le_pow_left₀ (by norm_num)
  linarith only [h]

theorem frontier_expFour_upper :
    Real.exp 4 ≤ (2.71828182845904523538 : ℝ)^4 := by
  have he : Real.exp 4 = Real.exp 1 ^ 4 := by norm_num [← Real.exp_natCast_mul]
  rw [he]
  have h := (abs_sub_le_iff.mp Real.exp_one_near_20).1
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  linarith only [h]

end Paper

