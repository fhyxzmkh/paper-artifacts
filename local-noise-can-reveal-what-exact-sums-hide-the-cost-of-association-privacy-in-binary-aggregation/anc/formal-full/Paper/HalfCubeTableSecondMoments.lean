import Paper.HalfCubePair
import Paper.HalfCubeTableNumeric

set_option autoImplicit false

namespace Paper

theorem cubeSecondMoment_of_equalGain_pairwise {T : ℕ} (q : MaskLaw T) {g : ℝ}
    (hGain : ∀ i, q.gain i = g)
    (hPair : ∀ i j, i ≠ j →
      (∑ y, q.weight y * (sign (y i) * sign (y j))) = q.gain i * q.gain j) :
    (∑ y, q.weight y * (cubeSignSum y ^ 2 - (T : ℝ))) = (T : ℝ) * (T - 1) * g ^ 2 := by
  have hMean : (∑ y, q.weight y * cubeSignSum y) = (T : ℝ) * g := by
    simp only [cubeSignSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    change (∑ i, q.gain i) = _
    simp only [hGain, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hEntry (i j : Fin T) :
      covariance q.weight (fun y => sign (y i)) (fun y => sign (y j)) =
        if i = j then 1 - g ^ 2 else 0 := by
    change (∑ y, q.weight y * (sign (y i) * sign (y j))) - q.gain i * q.gain j = _
    by_cases h : i = j
    · subst j
      have hUnit (y : Row T) : sign (y i) * sign (y i) = 1 := by
        cases y i <;> norm_num [sign]
      simp [hUnit, q.mass, hGain, pow_two]
    · simp [hPair i j h, h]
  have hVar : covariance q.weight cubeSignSum cubeSignSum = (T : ℝ) * (1 - g ^ 2) := by
    change covariance q.weight (blockSignSum Finset.univ) (blockSignSum Finset.univ) = _
    rw [covariance_blockSignSums]
    simp [hEntry, nsmul_eq_mul]
    ring
  change (∑ y, q.weight y * (cubeSignSum y * cubeSignSum y)) -
    (∑ y, q.weight y * cubeSignSum y) * (∑ y, q.weight y * cubeSignSum y) = _ at hVar
  rw [hMean] at hVar
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.mass, one_mul, pow_two]
  nlinarith only [hVar]

theorem integerThreshold_pairMismatch_of_cubeSecondMoment {T : ℕ} {R : ℝ}
    (hR : 1 ≤ R) (k : ℕ) (t : Fin T)
    (hMismatch :
      let q := integerThresholdMask T R hR k
      (∑ y, q.weight y * (cubeSignSum y ^ 2 - (T : ℝ))) ≠ (T : ℝ) * (T - 1) * (q.gain t)^2) :
    let q := integerThresholdMask T R hR k
    ∃ i j, i ≠ j ∧
      (∑ y, q.weight y * (sign (y i) * sign (y j))) ≠ q.gain i * q.gain j := by
  let q := integerThresholdMask T R hR k
  dsimp only
  by_contra! hPair
  have hGain (i : Fin T) : q.gain i = q.gain t := by
    dsimp only [q]
    rw [integerThresholdMask_gain_eq_meanScore, integerThresholdMask_gain_eq_meanScore]
  exact hMismatch (cubeSecondMoment_of_equalGain_pairwise q hGain hPair)

theorem integerThresholdTable65_budgetOne_not_pairwise :
    let q := integerThresholdMask 65 (Real.exp 1) (Real.one_le_exp_iff.2 (by norm_num)) 35
    ∃ i j, i ≠ j ∧
      (∑ y, q.weight y * (sign (y i) * sign (y j))) ≠ q.gain i * q.gain j :=
  integerThreshold_pairMismatch_of_cubeSecondMoment (by exact Real.one_le_exp_iff.2 (by norm_num)) 35 0
    (by simpa only [Nat.cast_ofNat, show (65 : ℝ) - 1 = 64 by norm_num] using
      integerThresholdTable65_budgetOne_secondMoment_mismatch 0)

theorem integerThresholdTable65_budgetTwo_not_pairwise :
    let q := integerThresholdMask 65 (Real.exp 2) (Real.one_le_exp_iff.2 (by norm_num)) 36
    ∃ i j, i ≠ j ∧
      (∑ y, q.weight y * (sign (y i) * sign (y j))) ≠ q.gain i * q.gain j :=
  integerThreshold_pairMismatch_of_cubeSecondMoment (by exact Real.one_le_exp_iff.2 (by norm_num)) 36 0
    (by simpa only [Nat.cast_ofNat, show (65 : ℝ) - 1 = 64 by norm_num] using
      integerThresholdTable65_budgetTwo_secondMoment_mismatch 0)

theorem integerThresholdTable65_budgetFour_not_pairwise :
    let q := integerThresholdMask 65 (Real.exp 4) (Real.one_le_exp_iff.2 (by norm_num)) 39
    ∃ i j, i ≠ j ∧
      (∑ y, q.weight y * (sign (y i) * sign (y j))) ≠ q.gain i * q.gain j :=
  integerThreshold_pairMismatch_of_cubeSecondMoment (by exact Real.one_le_exp_iff.2 (by norm_num)) 39 0
    (by simpa only [Nat.cast_ofNat, show (65 : ℝ) - 1 = 64 by norm_num] using
      integerThresholdTable65_budgetFour_secondMoment_mismatch 0)

end Paper
