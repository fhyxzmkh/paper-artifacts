import Paper.ClippedProductCertificate

open scoped BigOperators

set_option autoImplicit false

namespace Paper

open ScalarRisk

noncomputable def clipGainSlack (n : ℕ) : ℝ := 1 / ((n : ℝ) * 2^40)

theorem table2ClippedMask_gain_error {n T num den A B : ℕ}
    (hn : 0 < n) (hnd : num < den) (hA : 0 < A)
    (hL1 : (2*n*2^40) * clippedRawL1Numerator T (den-num) (den+num) A B ≤ clipProductFull T den)
    (t : Fin T) :
    |(table2ClippedMask T num den A B (Nat.zero_lt_of_lt hnd) hA).gain t -
      clipInputGain num den| ≤ clipGainSlack n := by
  have hd := Nat.zero_lt_of_lt hnd
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hg : ∀ _ : Fin T, clipInputGain num den ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    unfold clipInputGain
    exact ⟨by positivity, (div_le_one hd').2 (by exact_mod_cast hnd.le)⟩
  let p := productMask (fun _ => clipInputGain num den) hg
  let q := table2ClippedMask T num den A B hd hA
  let R := clippedRawL1Numerator T (den-num) (den+num) A B
  let F := clipProductFull T den
  have hF : 0 < (F : ℝ) := by unfold F clipProductFull; positivity
  have hTv : TV q.weight p.weight ≤ (R : ℝ) / F := table2ClippedMask_TV_le hnd hA
  have hMass : (2*(n : ℝ)*2^40) * (R : ℝ) ≤ F := by exact_mod_cast hL1
  have hScaled : (2*(n : ℝ)*2^40) * TV q.weight p.weight ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hTv (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_one hF).2 hMass
  have hGain := MaskLaw.gain_abs_sub_le_rowTV q p t
  have hRef : p.gain t = clipInputGain num den := productMask_gain _ _ t
  rw [hRef] at hGain
  refine hGain.trans ?_
  unfold clipGainSlack
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hScaled]

private theorem tableFactor_antitone {T : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    directInversionErrorFactor T b ≤ directInversionErrorFactor T a := by
  unfold directInversionErrorFactor
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_right
    (one_div_le_one_div_of_le (pow_pos ha _) (pow_le_pow_left₀ ha.le hab _)) _

/-- Comparison of the actual worst-coordinate inversion losses in Table 2. -/
def Table2ClippedComparison (n T : ℕ) (clip matched : MaskLaw T) (m : ℝ) : Prop :=
  ∀ (x : Matrix n T) (t : Fin T),
    let Clipped := loss clip.channel x t (fun k => invertGain n (clip.gain t) (k t))
    let Matched := loss matched.channel x t (fun k => invertGain n m (k t))
    (61/10 : ℝ) * Matched ≤ Clipped ∧ Clipped ≤ (105/10 : ℝ) * Matched

theorem table2ClippedComparison_of_rawL1 {n T num den A B : ℕ}
    (hn : 0 < n) (hT : 0 < T) (hnd : num < den) (hA : 0 < A)
    (hL1 : (2*n*2^40) * clippedRawL1Numerator T (den-num) (den+num) A B ≤ clipProductFull T den)
    {q : MaskLaw T} {m : ℝ} (hm : Calibrated q.channel (fun _ => m))
    (hPos : 0 < clipInputGain num den - clipGainSlack n)
    (hlo : (61/10 : ℝ) * directInversionErrorFactor T m ≤
      directInversionErrorFactor T (clipInputGain num den + clipGainSlack n))
    (hhi : directInversionErrorFactor T (clipInputGain num den - clipGainSlack n) ≤
      (105/10 : ℝ) * directInversionErrorFactor T m) :
    Table2ClippedComparison n T
      (table2ClippedMask T num den A B (Nat.zero_lt_of_lt hnd) hA) q m := by
  let p := table2ClippedMask T num den A B (Nat.zero_lt_of_lt hnd) hA
  have hg (t : Fin T) :
      clipInputGain num den - clipGainSlack n ≤ p.gain t ∧
      p.gain t ≤ clipInputGain num den + clipGainSlack n := by
    have h := abs_le.mp (table2ClippedMask_gain_error hn hnd hA hL1 t)
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hpg (t : Fin T) : 0 < p.gain t := hPos.trans_le (hg t).1
  have hp := (p.channel_calibrated_iff p.gain).2 fun t => ⟨hpg t, rfl⟩
  intro x t
  change (61/10 : ℝ) * loss q.channel x t (fun k => invertGain n m (k t)) ≤
      loss p.channel x t (fun k => invertGain n (p.gain t) (k t)) ∧
    loss p.channel x t (fun k => invertGain n (p.gain t) (k t)) ≤
      (105/10 : ℝ) * loss q.channel x t (fun k => invertGain n m (k t))
  rw [column_loss_eq_scalar hm, column_loss_eq_scalar hp,
    invertGain_squaredError_eq_tableFactor hn hT (hm t).1.ne',
    invertGain_squaredError_eq_tableFactor hn hT (hpg t).ne']
  rw [mul_left_comm (61/10 : ℝ), mul_left_comm (105/10 : ℝ)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hlo.trans (tableFactor_antitone (hpg t) (hg t).2)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (tableFactor_antitone hPos (hg t).1).trans hhi

end Paper
