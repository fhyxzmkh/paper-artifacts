import Paper.FiniteThresholdOptimality
import Paper.FiniteFrontierCertificate

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Paper

def ThresholdChannelCertificate (T k : ℕ) (lo hi : ℝ) : Prop :=
  ∀ t : Fin T, let q := tableThresholdMask T 4 k
    PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => q.gain t) ∧
      q.gain t ∈ Set.Icc lo hi ∧
      ∀ (p : MaskLaw T) (g : ℝ), PureLDP p.channel 4 → (∀ j, p.gain j = g) → g ≤ q.gain t

private theorem thresholdChannelCertificate (T k : ℕ) {lo hi : ℝ} (hlo : 0 < lo)
    (hg : ∀ t : Fin T, (tableThresholdMask T 4 k).gain t ∈ Set.Icc lo hi)
    (hBracket : ∀ _t : Fin T,
      2 * (k : ℝ) - 2 - T ≤ integerThresholdMeanScore T (Real.exp 4) k ∧
        integerThresholdMeanScore T (Real.exp 4) k ≤ 2 * (k : ℝ) - T) :
    ThresholdChannelCertificate T k lo hi := by
  intro t
  let q := tableThresholdMask T 4 k
  have hCal : Calibrated q.channel (fun _ => q.gain t) := (q.channel_calibrated_iff _).2 fun j =>
    ⟨hlo.trans_le (hg t).1, by simp only [q, tableThresholdMask_gain]⟩
  refine ⟨integerThresholdMask_pureLDP (by norm_num : (0 : ℝ) ≤ 4) k, hCal, hg t, ?_⟩
  intro p g hp h
  exact threshold_gain_optimal_homogeneous t k hp h (hBracket t).1 (hBracket t).2

theorem finiteThresholdChannel_64 :
    ThresholdChannelCertificate 64 39 0.188266910572 0.188266910574 := by
  apply thresholdChannelCertificate 64 39 (by norm_num)
  · exact table4_threshold_gain_bounds
  · intro t
    obtain ⟨h₀,h₁⟩ := table4_threshold_gain_bounds t
    rw [tableThresholdMask_gain] at h₀ h₁
    exact ⟨by norm_num at h₀ ⊢; linarith only [h₀], by norm_num at h₁ ⊢; linarith only [h₁]⟩

private theorem thresholdCount16_11 : thresholdTailCount 16 11 = 6885 := by
  have h := thresholdTailCount_compressed (m := 8) (k := 11) (by decide) (by decide)
  change thresholdTailCount 16 11 = (2^16 - (16 : ℕ).choose 8)/2 -
    ∑ j ∈ Finset.Ico 9 11, (16 : ℕ).choose j at h
  rw [h, ← thresholdTailBlock_eq 16 9 2,
    Nat.choose_eq_factorial_div_factorial (by decide : 8 ≤ 16),
    Nat.choose_eq_factorial_div_factorial (by decide : 9 ≤ 16)]
  decide +kernel

private theorem thresholdMoment16_11 :
    integerThresholdMeanScore 16 (Real.exp 4) 11 =
      thresholdScoreFromCounts 16 6885 48048 (Real.exp 4) := by
  have ha : 11 * (16 : ℕ).choose 11 = 48048 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 16)]
    decide +kernel
  rw [integerThresholdMeanScore_eq_tail (by decide), thresholdCount16_11, ha]
  rfl

theorem finiteThresholdGain_16 (t : Fin 16) :
    (tableThresholdMask 16 4 11).gain t ∈ Set.Icc 0.370387328637 0.370387328639 := by
  have hR : 1 ≤ Real.exp 4 := Real.one_le_exp_iff.2 (by norm_num)
  have h₀ := thresholdScoreFromCounts_mono 16 6885 48048 (by norm_num) frontier_expFour_lower
  have h₁ := thresholdScoreFromCounts_mono 16 6885 48048 hR frontier_expFour_upper
  rw [tableThresholdMask_gain, show Real.exp (↑(4 : ℕ)) = Real.exp (4 : ℝ) by norm_num, thresholdMoment16_11]
  constructor
  · calc
      (0.370387328637 : ℝ) ≤ thresholdScoreFromCounts 16 6885 48048 ((2.71828182845904523534 : ℝ)^4) / 16 := by
        norm_num [thresholdScoreFromCounts]
      _ ≤ _ := div_le_div_of_nonneg_right h₀ (by norm_num)
  · calc
      _ ≤ thresholdScoreFromCounts 16 6885 48048 ((2.71828182845904523538 : ℝ)^4) / 16 :=
        div_le_div_of_nonneg_right h₁ (by norm_num)
      _ ≤ 0.370387328639 := by norm_num [thresholdScoreFromCounts]

theorem finiteThresholdChannel_16 :
    ThresholdChannelCertificate 16 11 0.370387328637 0.370387328639 := by
  apply thresholdChannelCertificate 16 11 (by norm_num)
  · exact finiteThresholdGain_16
  · intro t
    obtain ⟨h₀,h₁⟩ := finiteThresholdGain_16 t
    rw [tableThresholdMask_gain] at h₀ h₁
    exact ⟨by norm_num at h₀ ⊢; linarith only [h₀], by norm_num at h₁ ⊢; linarith only [h₁]⟩

private theorem thresholdCount256_141 : thresholdTailCount 256 141 = 6831600386866363691587155310903839173515032333141164934917540588393996906429 := by
  have h := thresholdTailCount_compressed (m := 128) (k := 141) (by decide) (by decide)
  change thresholdTailCount 256 141 = (2^256 - (256 : ℕ).choose 128)/2 -
    ∑ j ∈ Finset.Ico 129 141, (256 : ℕ).choose j at h
  rw [h, ← thresholdTailBlock_eq 256 129 12,
    Nat.choose_eq_factorial_div_factorial (by decide : 128 ≤ 256),
    Nat.choose_eq_factorial_div_factorial (by decide : 129 ≤ 256)]
  decide +kernel

private theorem thresholdMoment256_141 :
    integerThresholdMeanScore 256 (Real.exp 4) 141 =
      thresholdScoreFromCounts 256 6831600386866363691587155310903839173515032333141164934917540588393996906429 217843833593290753646141801296754233719580984180374999045034381321657658131200 (Real.exp 4) := by
  have ha : 141 * (256 : ℕ).choose 141 = 217843833593290753646141801296754233719580984180374999045034381321657658131200 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 141 ≤ 256)]
    decide +kernel
  rw [integerThresholdMeanScore_eq_tail (by decide), thresholdCount256_141, ha]
  rfl

theorem finiteThresholdGain_256 (t : Fin 256) :
    (tableThresholdMask 256 4 141).gain t ∈ Set.Icc 0.094634656270 0.094634656273 := by
  have hR : 1 ≤ Real.exp 4 := Real.one_le_exp_iff.2 (by norm_num)
  have h₀ := thresholdScoreFromCounts_mono 256 6831600386866363691587155310903839173515032333141164934917540588393996906429 217843833593290753646141801296754233719580984180374999045034381321657658131200 (by norm_num) frontier_expFour_lower
  have h₁ := thresholdScoreFromCounts_mono 256 6831600386866363691587155310903839173515032333141164934917540588393996906429 217843833593290753646141801296754233719580984180374999045034381321657658131200 hR frontier_expFour_upper
  rw [tableThresholdMask_gain, show Real.exp (↑(4 : ℕ)) = Real.exp (4 : ℝ) by norm_num, thresholdMoment256_141]
  constructor
  · calc
      (0.094634656270 : ℝ) ≤ thresholdScoreFromCounts 256 6831600386866363691587155310903839173515032333141164934917540588393996906429 217843833593290753646141801296754233719580984180374999045034381321657658131200 ((2.71828182845904523534 : ℝ)^4) / 256 := by
        norm_num [thresholdScoreFromCounts]
      _ ≤ _ := div_le_div_of_nonneg_right h₀ (by norm_num)
  · calc
      _ ≤ thresholdScoreFromCounts 256 6831600386866363691587155310903839173515032333141164934917540588393996906429 217843833593290753646141801296754233719580984180374999045034381321657658131200 ((2.71828182845904523538 : ℝ)^4) / 256 :=
        div_le_div_of_nonneg_right h₁ (by norm_num)
      _ ≤ 0.094634656273 := by norm_num [thresholdScoreFromCounts]

theorem finiteThresholdChannel_256 :
    ThresholdChannelCertificate 256 141 0.094634656270 0.094634656273 := by
  apply thresholdChannelCertificate 256 141 (by norm_num)
  · exact finiteThresholdGain_256
  · intro t
    obtain ⟨h₀,h₁⟩ := finiteThresholdGain_256 t
    rw [tableThresholdMask_gain] at h₀ h₁
    exact ⟨by norm_num at h₀ ⊢; linarith only [h₀], by norm_num at h₁ ⊢; linarith only [h₁]⟩

end Paper

