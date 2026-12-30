import Paper.RawOddWords
import Paper.FairProjectionMoments
import Paper.EvenMomentWalsh
import Paper.MixedAverage
import Paper.ExactBudget

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T h : ℕ}

noncomputable def rawMomentFactor : ℝ := 2*Real.exp (1/2)

theorem evenWordCount_upper (hT : 0 < T) (hh : 0 < h) {k : ℕ} (hk : k ≤ h) :
    (Fintype.card (EvenWords T k) : ℝ) ≤ rawMomentFactor^k * (h : ℝ)^k * (Real.sqrt T)^k := by
  let A := rawMomentFactor
  have hA : 1 ≤ A := by
    unfold A rawMomentFactor
    linarith [Real.one_le_exp_iff.mpr (show 0 ≤ (1 : ℝ)/2 by norm_num)]
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  by_cases hp : 0 < Fintype.card (EvenWords T k)
  · obtain ⟨r,hr⟩ := evenWordCount_length_even (T := T) hp
    have hke : k = 2*r := by omega
    have hfac : (Fintype.card (EvenWords T k) : ℝ) =
        fairSignMoment T k * (Real.sqrt T)^k := by
      rw [hke, fairSignMoment_eq_evenWords_card hT, pow_mul, Real.sq_sqrt hT₀.le,
        div_mul_cancel₀ _ (pow_ne_zero _ hT₀.ne')]
    have hM : fairSignMoment T k ≤ (A*(h : ℝ))^k := by
      by_cases hk₀ : 0 < k
      · have hAbs : fairSignMoment T k = uniformMean (fun y : Row T => |normalizedSignSum y|^k) := by
          rw [hke]
          unfold fairSignMoment
          congr 1
          funext y
          rw [pow_mul, pow_mul, sq_abs]
        have hroot : Real.sqrt (k : ℝ) ≤ (h : ℝ) := by
          calc
            _ ≤ Real.sqrt (h : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk)
            _ ≤ _ := by
              have hh₀ : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
              have hp := mul_nonneg hh₀ (sub_nonneg.mpr hh₁)
              exact Real.sqrt_le_iff.mpr ⟨hh₀, by nlinarith⟩
        rw [hAbs]
        exact (uniform_normalizedSignSum_abs_moment_sqrt hT hk₀).trans
          (pow_le_pow_left₀ (mul_nonneg hA₀ (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left hroot hA₀) k)
      · have hkz : k = 0 := by omega
        have hcard : (Fintype.card (Row T) : ℝ) ≠ 0 := by rw [cube_card]; positivity
        rw [hkz]
        simp only [fairSignMoment, pow_zero, uniformMean, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, div_self hcard, le_refl]
    rw [hfac, ← mul_pow]
    exact mul_le_mul_of_nonneg_right hM (pow_nonneg (Real.sqrt_nonneg _) _)
  · have hz : Fintype.card (EvenWords T k) = 0 := by omega
    rw [hz, Nat.cast_zero]
    positivity

theorem rawOddCoefficient_le (hT : 0 < T) (hh : 0 < h) {I : Finset (Fin T)} (hI : I.card ≤ h) :
    walshCoeff (fun u : Row T => (normalizedSignSum u)^h) I ≤
      rawMomentFactor^h*(h : ℝ)^h*((I.card.factorial : ℝ)/(Real.sqrt T)^I.card) := by
  let A := rawMomentFactor
  let L := Real.sqrt (T : ℝ)
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  have hL : 0 < L := Real.sqrt_pos.mpr hT₀
  have hA : 1 ≤ A := by
    unfold A rawMomentFactor
    linarith [Real.one_le_exp_iff.mpr (show 0 ≤ (1 : ℝ)/2 by norm_num)]
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hF : (1 : ℝ) ≤ (I.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc := oddWordCount_le_even_after_delete h h le_rfl I
  rw [oddWordCount_empty_eq_evenWords] at hc
  have hc' : (oddWordCount h I : ℝ) ≤
      (h : ℝ)^I.card*(Fintype.card (EvenWords T (h-I.card)) : ℝ) := by exact_mod_cast hc
  have he := evenWordCount_upper hT hh (show h-I.card ≤ h by omega)
  rw [normalizedSignSum_pow_walshCoeff]
  change (oddWordCount h I : ℝ)/L^h ≤ A^h*(h : ℝ)^h*((I.card.factorial : ℝ)/L^I.card)
  calc
    _ ≤ ((h : ℝ)^I.card*(A^(h-I.card)*(h : ℝ)^(h-I.card)*L^(h-I.card)))/L^h :=
      div_le_div_of_nonneg_right (hc'.trans (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity)
    _ ≤ ((h : ℝ)^I.card*(A^h*(h : ℝ)^(h-I.card)*L^(h-I.card)))/L^h := by
      gcongr
      exact Nat.sub_le _ _
    _ = A^h*(h : ℝ)^h*(1/L^I.card) := by
      have hsplit : I.card+(h-I.card)=h := by omega
      have hpL : L^h = L^I.card * L^(h-I.card) := (congrArg (L ^ ·) hsplit).symm.trans (pow_add L _ _)
      have hpH : (h : ℝ)^h = (h : ℝ)^I.card * (h : ℝ)^(h-I.card) :=
        (congrArg ((h : ℝ) ^ ·) hsplit).symm.trans (pow_add (h : ℝ) _ _)
      rw [hpL,hpH]
      have hLa : L^I.card ≠ 0 := pow_ne_zero _ hL.ne'
      have hLb : L^(h-I.card) ≠ 0 := pow_ne_zero _ hL.ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hF (by positivity)) (by positivity)

private theorem rawMoment_expand (q : MaskLaw T) (h : ℕ) :
    (∑ u, q.weight u*(normalizedSignSum u)^h) =
      ∑ I, walshCoeff (fun u : Row T => (normalizedSignSum u)^h) I * q.moment I := by
  have he : (∑ u, q.weight u*(normalizedSignSum u)^h) =
      ∑ u, ∑ I, q.weight u*(walshCoeff (fun u : Row T => (normalizedSignSum u)^h) I*walshChar I u) := by
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.mul_sum, walsh_inversion]
  rw [he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  simp only [MaskLaw.moment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem averagedMask_moment_singleton_of_calibrated (Q : Channel T) {μ : Fin T → ℝ}
    (hcal : Calibrated Q μ) (t : Fin T) : (averagedMask Q).moment {t} = μ t := by
  simp only [MaskLaw.moment, walshChar_singleton]
  rw [← avgMask_expect_of_reported Q (fun u => sign (u t))]
  have h (x : Row T) : ∑ y, Q.weight x y*sign (maskWith x y t) = μ t := by
    calc
      _ = ∑ y, sign (x t)*(Q.weight x y*sign (y t)) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [sign_maskWith]
        ring
      _ = μ t := by
        rw [← Finset.mul_sum, (hcal t).2 x]
        cases x t <;> norm_num [sign]
  simp only [h, uniformMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Row T) : ℝ) ≠ 0 := by rw [cube_card]; positivity
  exact mul_div_cancel_left₀ _ hc

theorem rawMomentGap_le_of_distinctMomentGap (Q : Channel T) {μ : Fin T → ℝ}
    (hcal : Calibrated Q μ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hT : 0 < T) (hh : 2 ≤ h) (hhT : h ≤ T) {B : ℝ} (hB : 0 ≤ B)
    (hscaled : ∀ j : ℕ, 2 ≤ j → j ≤ h → |scaledMixedMomentGap Q μ j| ≤ B) :
    |(∑ u, (averagedMask Q).weight u*(normalizedSignSum u)^h) -
      ∑ u, (productMask μ hμ).weight u*(normalizedSignSum u)^h| ≤
      (2*rawMomentFactor)^h * (h : ℝ)^h*B := by
  classical
  let q := averagedMask Q
  let p := productMask μ hμ
  let s := Real.sqrt (T : ℝ)
  let C := rawMomentFactor^h * (h : ℝ)^h
  let W (I : Finset (Fin T)) := walshCoeff (fun u : Row T => (normalizedSignSum u)^h) I
  let G (I : Finset (Fin T)) := q.moment I - p.moment I
  let Sets (j : ℕ) := (Finset.univ : Finset (Fin T)).powersetCard j
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by unfold C rawMomentFactor; positivity
  have hW₀ (I : Finset (Fin T)) : 0 ≤ W I := normalizedSignSum_pow_walshCoeff_nonneg h I
  have hW_eq {I J : Finset (Fin T)} (hIJ : I.card = J.card) : W I = W J := by
    unfold W
    simp only [normalizedSignSum_pow_walshCoeff]
    change (oddWordCount h I : ℝ)/s^h = (oddWordCount h J : ℝ)/s^h
    rw [oddWordCount_eq_of_card_eq h hIJ]
  have hW_zero {I : Finset (Fin T)} (hI : h < I.card) : W I = 0 := by
    unfold W
    rw [normalizedSignSum_pow_walshCoeff]
    change (oddWordCount h I : ℝ)/s^h = 0
    rw [oddWordCount_eq_zero_of_lt_card h hI, Nat.cast_zero, zero_div]
  have hG_zero {I : Finset (Fin T)} (hI : I.card < 2) : G I = 0 := by
    unfold G
    by_cases hz : I.card = 0
    · rw [Finset.card_eq_zero.mp hz]
      simp [MaskLaw.moment, q.mass, p.mass]
    · obtain ⟨t,ht⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
      rw [ht, averagedMask_moment_singleton_of_calibrated Q hcal, productMask_moment]
      simp
  have hgroup :
      (∑ I, W I*G I) = ∑ j ∈ Finset.range (h+1), ∑ I ∈ Sets j, W I*G I := by
    calc
      _ = ∑ I ∈ (Finset.univ : Finset (Fin T)).powerset, W I*G I := by simp
      _ = ∑ j ∈ Finset.range (T+1), ∑ I ∈ Sets j, W I*G I := by
        rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj'
        apply Finset.sum_eq_zero
        intro I hI
        have he := (Finset.mem_powersetCard.mp hI).2
        simp only [Finset.mem_range] at hj'
        rw [hW_zero (by omega), zero_mul]
  have hsum_convert (j : ℕ) (sS : Sets j) :
      |∑ I ∈ Sets j, W I*G I| = W sS.val * |∑ I ∈ Sets j, G I| := by
    have hI₀ := (Finset.mem_powersetCard.mp sS.property).2
    have he : (∑ I ∈ Sets j, W I*G I) =
        ∑ I ∈ Sets j, W sS.val*G I := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [hW_eq ((Finset.mem_powersetCard.mp hI).2.trans hI₀.symm)]
    rw [he, ← Finset.mul_sum, abs_mul, abs_of_nonneg (hW₀ _)]
  have hmoment (j : ℕ) :
      ((j.factorial : ℝ)/s^j) * |∑ I ∈ Sets j, G I| = |scaledMixedMomentGap Q μ j| := by
    have hsets : Sets j = (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j) := by
      ext I
      simp [Sets]
    rw [hsets, scaledMixedMomentGap, abs_mul]
    have hn : 0 ≤ (j.factorial : ℝ) / (Real.sqrt T)^j := by positivity
    rw [abs_of_nonneg hn]
    simp only [G,p,productMask_moment]
    rfl
  have hterm (j : ℕ) (hj : j ∈ Finset.range (h+1)) :
      |∑ I ∈ Sets j, W I*G I| ≤ C*B := by
    have hj' : j ≤ h := by have := Finset.mem_range.mp hj; omega
    by_cases hj₂ : 2 ≤ j
    · obtain ⟨I,hI⟩ : (Sets j).Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hj'.trans hhT)
      let I₀ : Sets j := ⟨I,hI⟩
      have he := (Finset.mem_powersetCard.mp hI).2
      rw [hsum_convert j I₀]
      calc
        _ ≤ (C*((j.factorial : ℝ)/s^j)) * |∑ I ∈ Sets j, G I| :=
          mul_le_mul_of_nonneg_right (by simpa only [I₀,W,C,s,he] using
            (rawOddCoefficient_le hT (show 0 < h by omega) (show I.card ≤ h from he ▸ hj')))
            (abs_nonneg _)
        _ = C*|scaledMixedMomentGap Q μ j| := by rw [mul_assoc, hmoment]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hscaled j hj₂ hj') hC
    · have hzero : (∑ I ∈ Sets j, W I*G I) = 0 := by
        apply Finset.sum_eq_zero
        intro I hI
        have he := (Finset.mem_powersetCard.mp hI).2
        rw [hG_zero (by omega),mul_zero]
      rw [hzero,abs_zero]
      exact mul_nonneg hC hB
  change |(∑u, q.weight u*(normalizedSignSum u)^h) -
      ∑u, p.weight u*(normalizedSignSum u)^h| ≤ _
  rw [rawMoment_expand, rawMoment_expand, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  change |∑ I, W I*G I| ≤ _
  rw [hgroup]
  calc
    _ ≤ ∑ j ∈ Finset.range (h+1), |∑ I ∈ Sets j, W I*G I| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (h+1), C*B := Finset.sum_le_sum hterm
    _ = ((h+1 : ℕ) : ℝ)*(C*B) := by simp [nsmul_eq_mul]
    _ ≤ 2^h*(C*B) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := h))) (mul_nonneg hC hB)
    _ = _ := by unfold C; rw [mul_pow]; ring

end Paper

