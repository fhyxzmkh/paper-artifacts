import Paper.IntegerThresholdArithmetic
import Paper.ScalarRisk.Channel

set_option autoImplicit false

namespace Paper

open ScalarRisk

noncomputable def thresholdScoreFromCounts (T M A : ℕ) (R : ℝ) : ℝ :=
  (R-1) * A / (((2^T : ℕ) : ℝ) + (R-1)*M)

theorem thresholdScoreFromCounts_mono (T M A : ℕ) {R S : ℝ}
    (hR : 1 ≤ R) (hRS : R ≤ S) :
    thresholdScoreFromCounts T M A R ≤ thresholdScoreFromCounts T M A S := by
  have h₁ : 0 ≤ R-1 := sub_nonneg.mpr hR
  have h₂ : 0 ≤ S-1 := sub_nonneg.mpr (hR.trans hRS)
  unfold thresholdScoreFromCounts
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (sub_nonneg.mpr hRS))
    (Nat.cast_nonneg (α := ℝ) (2^T))]

private theorem tableThreshold_expBounds (eps : ℕ) :
    (2.7182818283 : ℝ)^eps ≤ Real.exp eps ∧
      Real.exp eps ≤ (2.7182818286 : ℝ)^eps := by
  rw [show (eps : ℝ) = (eps : ℝ)*1 by ring, Real.exp_natCast_mul]
  exact ⟨pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _,
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _⟩

noncomputable def tableThresholdMask (T eps k : ℕ) : MaskLaw T :=
  integerThresholdMask T (Real.exp eps) (Real.one_le_exp_iff.2 (by positivity)) k

theorem tableThresholdMask_gain (T eps k : ℕ) (t : Fin T) :
    (tableThresholdMask T eps k).gain t = integerThresholdMeanScore T (Real.exp eps) k / T :=
  integerThresholdMask_gain_eq_meanScore _ k t

noncomputable def tableThresholdLoss {n T : ℕ} (eps k : ℕ) (x : Matrix n T) (t : Fin T) : ℝ :=
  loss (tableThresholdMask T eps k).channel x t
    (fun c => invertGain n ((tableThresholdMask T eps k).gain t) (c t))

theorem tableThresholdLoss_eq_factor {n T eps k : ℕ} (hn : 0 < n) (hT : 0 < T)
    (x : Matrix n T) (t : Fin T) (hg : 0 < (tableThresholdMask T eps k).gain t) :
    tableThresholdLoss eps k x t =
      ((T : ℝ) / n) * directInversionErrorFactor T ((tableThresholdMask T eps k).gain t) := by
  have hCal : Calibrated (tableThresholdMask T eps k).channel (tableThresholdMask T eps k).gain :=
    ((tableThresholdMask T eps k).channel_calibrated_iff _).2 fun s => ⟨by
      simpa only [tableThresholdMask_gain] using hg, rfl⟩
  rw [tableThresholdLoss, column_loss_eq_scalar hCal,
    invertGain_squaredError_eq_tableFactor hn hT hg.ne']

private theorem thresholdErrorFactor_antitone {T : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    directInversionErrorFactor T b ≤ directInversionErrorFactor T a := by
  unfold directInversionErrorFactor
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_right (one_div_le_one_div_of_le (pow_pos ha _) (pow_le_pow_left₀ ha.le hab _)) _

/-- Pure privacy, positive gain, the certified risk bound, and optimality over
all integer thresholds having a defined direct-inversion rule. -/
def Table2ThresholdCertificate (n T eps k : ℕ) (upper : ℝ) : Prop :=
  PureLDP (tableThresholdMask T eps k).channel eps ∧
    (∀ t : Fin T, 0 < (tableThresholdMask T eps k).gain t) ∧
    (∀ (x : Matrix n T) (t : Fin T), tableThresholdLoss eps k x t ≤ upper) ∧
    ∀ (j : ℕ) (x : Matrix n T) (t : Fin T), 0 < (tableThresholdMask T eps j).gain t →
      tableThresholdLoss eps k x t ≤ tableThresholdLoss eps j x t

theorem table2ThresholdCertificate_of_counts {n T eps k M A : ℕ} {gFloor upper : ℝ}
    (hn : 0 < n) (hT : 0 < T) (hk : k ≤ T+1)
    (hM : thresholdTailCount T k = M) (hA : k*T.choose k = A)
    (hRatioLo : 1 ≤ (2.7182818283 : ℝ)^eps)
    (hLeft : 2*(k : ℝ)-2-T ≤ thresholdScoreFromCounts T M A ((2.7182818283 : ℝ)^eps))
    (hRight : thresholdScoreFromCounts T M A ((2.7182818286 : ℝ)^eps) ≤ 2*(k : ℝ)-T)
    (hGain : gFloor ≤ thresholdScoreFromCounts T M A ((2.7182818283 : ℝ)^eps) / T)
    (hg : 0 < gFloor)
    (hError : ((T : ℝ)/n) * directInversionErrorFactor T gFloor ≤ upper) :
    Table2ThresholdCertificate n T eps k upper := by
  let R := Real.exp (eps : ℝ)
  have hR : 1 ≤ R := Real.one_le_exp_iff.2 (by positivity)
  have hscore : integerThresholdMeanScore T R k = thresholdScoreFromCounts T M A R := by
    rw [integerThresholdMeanScore_eq_tail hk, hM, hA, thresholdScoreFromCounts]
  obtain ⟨hL, hU⟩ := tableThreshold_expBounds eps
  have hlo : thresholdScoreFromCounts T M A ((2.7182818283 : ℝ)^eps) ≤
      integerThresholdMeanScore T R k := by
    rw [hscore]
    exact thresholdScoreFromCounts_mono T M A hRatioLo hL
  have hup : integerThresholdMeanScore T R k ≤
      thresholdScoreFromCounts T M A ((2.7182818286 : ℝ)^eps) :=
    hscore.trans_le (thresholdScoreFromCounts_mono T M A hR hU)
  have hopt (j : ℕ) : integerThresholdMeanScore T R j ≤ integerThresholdMeanScore T R k :=
    integerThresholdMeanScore_optimal_of_bracket hR k j (hLeft.trans hlo) (hup.trans hRight)
  have hFloor (t : Fin T) : gFloor ≤ (tableThresholdMask T eps k).gain t := by
    rw [tableThresholdMask_gain]
    exact hGain.trans (div_le_div_of_nonneg_right hlo (Nat.cast_nonneg _))
  have hPos (t : Fin T) : 0 < (tableThresholdMask T eps k).gain t := hg.trans_le (hFloor t)
  refine ⟨integerThresholdMask_pureLDP (by positivity) k, hPos, ?_, ?_⟩
  · intro x t
    rw [tableThresholdLoss_eq_factor hn hT x t (hPos t)]
    exact (mul_le_mul_of_nonneg_left (thresholdErrorFactor_antitone hg (hFloor t))
      (by positivity)).trans hError
  · intro j x t hj
    rw [tableThresholdLoss_eq_factor hn hT x t (hPos t), tableThresholdLoss_eq_factor hn hT x t hj]
    have hoptGain : (tableThresholdMask T eps j).gain t ≤ (tableThresholdMask T eps k).gain t := by
      simp only [tableThresholdMask_gain]
      exact div_le_div_of_nonneg_right (hopt j) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (thresholdErrorFactor_antitone hj hoptGain) (by positivity)

end Paper
