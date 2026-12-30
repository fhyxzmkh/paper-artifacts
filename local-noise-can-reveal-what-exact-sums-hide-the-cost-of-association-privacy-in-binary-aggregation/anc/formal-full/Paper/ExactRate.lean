import Paper.Classes
import Paper.Boundaries
import Paper.Cor10Bound
import Paper.FeedbackProduct
import Paper.Prop8
import Paper.Targets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

namespace Paper

open ScalarRisk

variable {n T : ℕ} {ε : ℝ}

private theorem cosh_nonnegative (x : ℝ) : 0 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  positivity

private theorem sinh_le_self_mul_cosh (x : ℝ) (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := Real.sinh) (f' := Real.cosh)
    (a := 0) (b := x) (C := Real.cosh x)
    (fun y _ => (Real.hasDerivAt_sinh y).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cosh_nonnegative y), Real.cosh_le_cosh,
        abs_of_nonneg hy.1, abs_of_nonneg hx]
      exact hy.2.le) x ⟨hx, le_rfl⟩
  have hs : 0 ≤ Real.sinh x := hx.trans (Real.self_le_sinh_iff.2 hx)
  simpa [Real.sinh_zero, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg hx, mul_comm] using h

noncomputable def exactGainConstant (ε : ℝ) : ℝ := ε / (2 * Real.cosh (ε / 2))

theorem exactGainConstant_pos (hε : 0 < ε) : 0 < exactGainConstant ε := by
  unfold exactGainConstant
  exact div_pos hε (mul_pos (by norm_num) (Real.cosh_pos _))

theorem exactGainConstant_div_le (hε : 0 < ε) (hT : 0 < T) :
    exactGainConstant ε / T ≤ equalGain ε T := by
  let z := ε / (2 * (T : ℝ))
  have hT₁ : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z ≤ ε / 2 := by
    dsimp [z]
    rw [← div_div]
    exact div_le_self (by positivity) hT₁
  have hc : Real.cosh z ≤ Real.cosh (ε / 2) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hz, abs_of_nonneg (by positivity : 0 ≤ ε / 2)]
    exact hz'
  calc
    exactGainConstant ε / T = z / Real.cosh (ε / 2) := by
      unfold exactGainConstant z
      ring
    _ ≤ z / Real.cosh z := div_le_div_of_nonneg_left hz (Real.cosh_pos _) hc
    _ ≤ equalGain ε T := by
      change z / Real.cosh z ≤ Real.tanh z
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_le_div_of_nonneg_right (Real.self_le_sinh_iff.2 hz) (cosh_nonnegative z)

theorem equalGain_le_div (hε : 0 < ε) (hT : 0 < T) :
    equalGain ε T ≤ ε / (2 * (T : ℝ)) := by
  let z := ε / (2 * (T : ℝ))
  have hz : 0 ≤ z := by dsimp [z]; positivity
  rw [equalGain, Real.tanh_eq_sinh_div_cosh]
  exact (div_le_iff₀ (Real.cosh_pos z)).2 (sinh_le_self_mul_cosh z hz)

theorem equalGain_scalarRisk_upper (hε : 0 < ε) (hT : 0 < T) (hn : 0 < n) :
    Rn n (equalGain ε T) ≤
      max (1 / 4) (1 / (4 * exactGainConstant ε ^ 2)) * rateTarget n T 0 := by
  let u := equalGain ε T
  let a := exactGainConstant ε
  have hu : 0 < u ∧ u < 1 := equalGain_bounds hε hT
  have ha : 0 < a := exactGainConstant_pos hε
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have htR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hconst := Rn_le_quarter (n := n) (g := u) ⟨hu.1.le, hu.2.le⟩
  have hvar := Rn_le_inversion hn ⟨hu.1.le, hu.2.le⟩ hu.1.ne'
  have hgu : a / T ≤ u := exactGainConstant_div_le hε hT
  have hgu' : a ≤ u * T := (div_le_iff₀ htR).1 hgu
  have hsq : a ^ 2 ≤ (u * T) ^ 2 :=
    pow_le_pow_left₀ ha.le hgu' 2
  have hb : (1 - u ^ 2) / (4 * n * u ^ 2) ≤ (1 / (4 * a ^ 2)) * ((T : ℝ) ^ 2 / n) := by
    have hdu : 0 < 4 * (n : ℝ) * u ^ 2 := mul_pos (mul_pos (by norm_num) hnR) (sq_pos_of_pos hu.1)
    have hda : 0 < 4 * (n : ℝ) * a ^ 2 := mul_pos (mul_pos (by norm_num) hnR) (sq_pos_of_pos ha)
    calc
      _ ≤ 1 / (4 * n * u ^ 2) := div_le_div_of_nonneg_right (by linarith [sq_nonneg u]) hdu.le
      _ ≤ (T : ℝ) ^ 2 / (4 * n * a ^ 2) := by
        apply (div_le_div_iff₀ hdu hda).2
        calc
          _ = (4 * (n : ℝ)) * a ^ 2 := by ring
          _ ≤ (4 * (n : ℝ)) * (u * T) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = _ := by ring
      _ = _ := by ring
  have hvar' := hvar.trans hb
  change Rn n u ≤ max (1 / 4) (1 / (4 * a ^ 2)) * rateTarget n T 0
  unfold rateTarget momentOrder
  simp only [ite_true, pow_two]
  by_cases hs : (T : ℝ) * T / n ≤ 1
  · rw [min_eq_right hs]
    simp only [pow_two] at hvar'
    have hsc : 0 ≤ (T : ℝ) * T / n := by positivity
    exact hvar'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsc)
  · rw [min_eq_left (le_of_not_ge hs), mul_one]
    exact hconst.trans (le_max_left _ _)

theorem optimalCoordinateRisk_zero_eq (hε : 0 < ε) (hT : 0 < T) (hn : 2 ≤ n) :
    optimalCoordinateRisk n T ε 0 = Rn n (equalGain ε T) := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  let q := equalGainMask hε hT
  have hq : q.channel ∈ admissibleChannels n T ε 0 := equalGainMask_admissible n hε hT le_rfl
  have hr : coordinateRisk n q.channel = Rn n (equalGain ε T) :=
    (equalGainMask_risk hε hT).2
  have hmem : coordinateRisk n q.channel ∈ coordinateRisk n '' admissibleChannels n T ε 0 :=
    ⟨q.channel, hq, rfl⟩
  unfold optimalCoordinateRisk
  apply le_antisymm
  · rw [← hr]
    exact csInf_le (admissibleCoordinateRisk_bddBelow n ε 0) hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro _ ⟨Q, ⟨hp, ⟨μ, hc⟩, hd⟩, rfl⟩
    have hz : D Q n = 0 := le_antisymm hd (D_mem_unitInterval Q n).1
    exact hr ▸ (proposition8_optimal_equalGain hε hT hn hc hp hz).2

theorem optimalRegularJointRisk_zero_eq (hε : 0 < ε) (hT : 0 < T) (hn : 2 ≤ n)
    {γ B : ℝ} (hγ : γ ≤ 1) (hB : 1 ≤ B) :
    optimalRegularJointRisk n T ε 0 γ B = Rn n (equalGain ε T) := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  let q := equalGainMask hε hT
  have hq : q.channel ∈ admissibleRegularChannels n T ε 0 γ B :=
    ⟨equalGainMask_admissible n hε hT le_rfl, q.channel_regular hγ hB⟩
  have hr : jointRisk n q.channel = Rn n (equalGain ε T) :=
    (equalGainMask_risk hε hT).1
  have hmem : jointRisk n q.channel ∈ jointRisk n '' admissibleRegularChannels n T ε 0 γ B :=
    ⟨q.channel, hq, rfl⟩
  unfold optimalRegularJointRisk
  apply le_antisymm
  · rw [← hr]
    exact csInf_le (admissibleRegularJointRisk_bddBelow n ε 0 γ B) hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro _ ⟨Q, ⟨⟨hp, ⟨μ, hc⟩, hd⟩, _⟩, rfl⟩
    have hz : D Q n = 0 := le_antisymm hd (D_mem_unitInterval Q n).1
    exact hr ▸ (proposition8_optimal_equalGain hε hT hn hc hp hz).1

noncomputable def exactScoreConstant (ε : ℝ) : ℝ := ε ^ 2 + Real.pi ^ 2

theorem exactScoreConstant_pos (ε : ℝ) : 0 < exactScoreConstant ε :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos Real.pi_pos)

theorem equalGain_scalarRisk_lower (hε : 0 < ε) (hT : 0 < T) (hn : 0 < n)
    (heT : ε ≤ T) (hnC : 4 * exactScoreConstant ε ≤ n) (hTC : 4 * exactScoreConstant ε ≤ (T : ℝ) ^ 2) :
    rateTarget n T 0 / (16 * exactScoreConstant ε) ≤ Rn n (equalGain ε T) := by
  let u := equalGain ε T
  let s := rateTarget n T 0
  let C := exactScoreConstant ε
  let d := (n : ℝ) * u ^ 2 / (1 - u ^ 2) + Real.pi ^ 2
  have hC : 0 < C := exactScoreConstant_pos ε
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have htR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hu := equalGain_bounds hε hT
  have hz : 0 < ε / (2 * (T : ℝ)) := by positivity
  have hhalf : u ≤ 1 / 2 := (equalGain_le_div hε hT).trans (by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (T : ℝ))).2
    linarith)
  have hu2 := pow_le_pow_left₀ hu.1.le hhalf 2
  have hsmallD : (1 : ℝ) / 2 ≤ 1 - u ^ 2 := by norm_num at hu2; linarith
  have hQ : u ^ 2 / (1 - u ^ 2) ≤ (ε / T) ^ 2 := by
    have hpos : 0 < 1 - u ^ 2 := by linarith
    apply (div_le_iff₀ hpos).2
    have hup := pow_le_pow_left₀ hu.1.le (equalGain_le_div hε hT) 2
    have heq : (ε / (2 * (T : ℝ))) ^ 2 = (ε / T) ^ 2 / 4 := by ring
    rw [heq] at hup
    exact hup.trans ((by nlinarith [sq_nonneg (ε / T)] : (ε / (T : ℝ)) ^ 2 / 4 ≤
      (ε / T) ^ 2 * (1 / 2)).trans (mul_le_mul_of_nonneg_left hsmallD (sq_nonneg _)))
  have hs : s = min 1 ((T : ℝ) ^ 2 / n) := by simp [s, rateTarget, momentOrder, pow_two]
  have hspos : 0 < s := by rw [hs]; positivity
  have hsone : s ≤ 1 := by rw [hs]; exact min_le_left _ _
  have hsT : (n : ℝ) * s ≤ (T : ℝ) ^ 2 := by
    rw [hs, mul_comm]
    exact (le_div_iff₀ hnR).1 (min_le_right _ _)
  have hns : 4 * C ≤ (n : ℝ) * s := by
    rw [hs]
    by_cases hh : (T : ℝ) ^ 2 / n ≤ 1
    · rw [min_eq_right hh, ← mul_div_assoc, mul_div_cancel_left₀ _ hnR.ne']
      exact hTC
    · rw [min_eq_left (le_of_not_ge hh), mul_one]
      exact hnC
  have hdpos : 0 < d := by
    unfold d
    refine add_pos_of_nonneg_of_pos ?_ (sq_pos_of_pos Real.pi_pos)
    exact div_nonneg (by positivity) (by linarith)
  have hdC : d * s ≤ C := by
    unfold d C exactScoreConstant
    rw [mul_div_assoc, add_mul, mul_right_comm (n : ℝ)]
    have ha : (n : ℝ) * s * (u ^ 2 / (1 - u ^ 2)) ≤ ε ^ 2 := by
      calc
        _ ≤ (T : ℝ) ^ 2 * (ε / T) ^ 2 :=
          mul_le_mul hsT hQ (div_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
        _ = ε ^ 2 := by rw [div_pow, mul_div_cancel₀ _ (by positivity)]
    exact add_le_add ha (mul_le_of_le_one_right (sq_nonneg _) hsone)
  have hInv : s / C ≤ d⁻¹ := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hC hdpos).2
    simpa only [mul_comm s d, one_mul] using hdC
  have hSmall : (1 : ℝ) / n ≤ (s / C) / 4 := by
    rw [div_div]
    apply (div_le_div_iff₀ hnR (by positivity)).2
    simpa only [one_mul, mul_comm C (4 : ℝ), mul_comm s (n : ℝ)] using hns
  have hroot := Real.sqrt_le_sqrt hInv
  have hsmallroot := Real.sqrt_le_sqrt hSmall
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
    Real.sqrt_div (div_nonneg hspos.le hC.le), show Real.sqrt 4 = 2 by norm_num] at hsmallroot
  have hmax : Real.sqrt (s / C) / 2 ≤
      max 0 (Real.sqrt d⁻¹ - 1 / Real.sqrt (n : ℝ)) := by
    refine le_trans ?_ (le_max_right _ _)
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hmax 2
  rw [div_pow, Real.sq_sqrt (div_nonneg hspos.le hC.le)] at hsq
  apply le_trans _ (scalarRisk_ge_approxScoreBound hn hu.1.le hu.2)
  unfold approxScoreBound
  change s / (16 * C) ≤ (1 / 4) * (max 0 (Real.sqrt d⁻¹ - 1 / Real.sqrt (n : ℝ))) ^ 2
  have he : s / (16 * C) = (1 / 4) * (s / C / (2 : ℝ) ^ 2) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- The zero-tolerance case of the arbitrary-tolerance rate, including a feedback witness. -/
theorem exactTolerance_rate (hε : 0 < ε) {γ B : ℝ} (hγ : γ ≤ 1) (hB : 1 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T →
        c * rateTarget n T 0 ≤ optimalRegularJointRisk n T ε 0 γ B ∧
        optimalRegularJointRisk n T ε 0 γ B = optimalCoordinateRisk n T ε 0 ∧
        optimalCoordinateRisk n T ε 0 ≤ C * rateTarget n T 0 ∧
        ∃ q : MaskLaw T, q.channel ∈ admissibleRegularChannels n T ε 0 γ B ∧
          Dfb q n = 0 ∧ jointRisk n q.channel = optimalRegularJointRisk n T ε 0 γ B := by
  let c := 1 / (16 * exactScoreConstant ε)
  let C := max (1 / 4 : ℝ) (1 / (4 * exactGainConstant ε ^ 2))
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (max ε (4 * exactScoreConstant ε)))
  have hn2 : (2 : ℝ) ≤ N := (le_max_left _ _).trans hN.le
  have hn2' : 2 ≤ N := by exact_mod_cast hn2
  have hεN : ε ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN.le)
  have hCN : 4 * exactScoreConstant ε ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN.le)
  have hcp : 0 < c := by unfold c; exact div_pos (by norm_num) (mul_pos (by norm_num) (exactScoreConstant_pos _))
  have hCp : 0 < C := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_left _ _)
  refine ⟨c, C, hcp, hCp, N, hn2', ?_⟩
  intro n T hn hT
  have hn' : 2 ≤ n := hn2'.trans hn
  have hT' : 0 < T := (by omega : 0 < N).trans_le hT
  have hTr : (N : ℝ) ≤ T := by exact_mod_cast hT
  have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
  have htone : (1 : ℝ) ≤ T := by exact_mod_cast hT'
  have ht2 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
  have hlow := equalGain_scalarRisk_lower hε hT' (by omega : 0 < n)
    (hεN.trans hTr) (hCN.trans hnr) ((hCN.trans hTr).trans ht2)
  have hhi := equalGain_scalarRisk_upper hε hT' (by omega : 0 < n)
  rw [optimalRegularJointRisk_zero_eq hε hT' hn' hγ hB, optimalCoordinateRisk_zero_eq hε hT' hn']
  let q := equalGainMask hε hT'
  refine ⟨?_, rfl, hhi, q, ⟨equalGainMask_admissible n hε hT' le_rfl, q.channel_regular hγ hB⟩,
    equalGainMask_Dfb_eq_zero hε hT', (equalGainMask_risk hε hT').1⟩
  change (1 / (16 * exactScoreConstant ε)) * rateTarget n T 0 ≤ _
  calc
    _ = rateTarget n T 0 / (16 * exactScoreConstant ε) := by ring
    _ ≤ _ := hlow

end Paper