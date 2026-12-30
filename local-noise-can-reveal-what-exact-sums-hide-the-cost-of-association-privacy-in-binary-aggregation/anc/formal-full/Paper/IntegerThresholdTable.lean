import Paper.HalfCubeGain
import Paper.HalfCubeTable

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def integerThresholdRaw (T : ℕ) (R : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if 2 * (k : ℝ) - (T : ℝ) ≤ s then R else 1

private theorem integerThresholdRaw_ge_one {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (s : ℝ) :
    1 ≤ integerThresholdRaw T R k s := by
  unfold integerThresholdRaw
  split <;> linarith

private theorem integerThresholdRaw_le_ratio {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (s : ℝ) :
    integerThresholdRaw T R k s ≤ R := by
  unfold integerThresholdRaw
  split <;> linarith

private theorem integerThresholdRowDenom_pos {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    0 < ∑ y : Row T, integerThresholdRaw T R k (cubeSignSum y) :=
  Finset.sum_pos (fun _ _ => zero_lt_one.trans_le (integerThresholdRaw_ge_one hR _ _))
    Finset.univ_nonempty

noncomputable def integerThresholdMask (T : ℕ) (R : ℝ) (hR : 1 ≤ R) (k : ℕ) : MaskLaw T where
  weight y := integerThresholdRaw T R k (cubeSignSum y) /
    (∑ z : Row T, integerThresholdRaw T R k (cubeSignSum z))
  nonneg y := div_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans
    (integerThresholdRaw_ge_one hR _ _)) (integerThresholdRowDenom_pos hR k).le
  mass := by rw [← Finset.sum_div, div_self (integerThresholdRowDenom_pos hR k).ne']

noncomputable def integerThresholdLevelWeight (R : ℝ) (k : ℕ) (j : Fin (T + 1)) : ℝ :=
  if k ≤ j.val then R else 1

noncomputable def integerThresholdLevelDenom (T : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin (T + 1), (Nat.choose T j.val : ℝ) * integerThresholdLevelWeight R k j

noncomputable def integerThresholdLevelNumer (T : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin (T + 1), (Nat.choose T j.val : ℝ) * integerThresholdLevelWeight R k j *
    (2 * (j.val : ℝ) - (T : ℝ))

noncomputable def integerThresholdMeanScore (T : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  integerThresholdLevelNumer T R k / integerThresholdLevelDenom T R k

private theorem integerThresholdRaw_eq_level (R : ℝ) (k : ℕ) (j : Fin (T + 1)) :
    integerThresholdRaw T R k (2 * (j.val : ℝ) - (T : ℝ)) = integerThresholdLevelWeight R k j := by
  simp only [integerThresholdRaw, integerThresholdLevelWeight, sub_le_sub_iff_right,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), Nat.cast_le]

private theorem integerThresholdLevelDenom_pos {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    0 < integerThresholdLevelDenom T R k := by
  unfold integerThresholdLevelDenom
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  apply mul_pos
  · exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)
  · rw [← integerThresholdRaw_eq_level]
    exact zero_lt_one.trans_le (integerThresholdRaw_ge_one hR _ _)

theorem integerThresholdMask_gain_eq_meanScore {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (t : Fin T) :
    (integerThresholdMask T R hR k).gain t = integerThresholdMeanScore T R k / (T : ℝ) := by
  let q := integerThresholdMask T R hR k
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt).ne'
  have hGain (s : Fin T) : q.gain s = q.gain t := by
    unfold q MaskLaw.gain integerThresholdMask
    exact cubeSignSum_weighted_coordinate_eq (fun u => integerThresholdRaw T R k u /
      (∑ y : Row T, integerThresholdRaw T R k (cubeSignSum y))) s t
  have hMass : (∑ y : Row T, integerThresholdRaw T R k (cubeSignSum y)) =
      integerThresholdLevelDenom T R k := by
    simpa only [integerThresholdRaw_eq_level, integerThresholdLevelDenom] using
      cubeSignSum_sum_by_count (T := T) (integerThresholdRaw T R k)
  have hNum : (∑ y : Row T, integerThresholdRaw T R k (cubeSignSum y) * cubeSignSum y) =
      integerThresholdLevelNumer T R k := by
    simpa only [integerThresholdRaw_eq_level, integerThresholdLevelNumer, mul_assoc] using
      cubeSignSum_sum_by_count (T := T) (fun s => integerThresholdRaw T R k s * s)
  apply (eq_div_iff hT).2
  calc
    _ = ∑ i, q.gain i := by
      simp only [hGain, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = ∑ y, q.weight y * cubeSignSum y := by
      unfold MaskLaw.gain cubeSignSum
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      change (∑ y : Row T, integerThresholdRaw T R k (cubeSignSum y) /
        (∑ z : Row T, integerThresholdRaw T R k (cubeSignSum z)) * cubeSignSum y) = _
      rw [hMass]
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, hNum, integerThresholdMeanScore]

theorem integerThresholdMeanScore_optimal_of_bracket {R : ℝ} (hR : 1 ≤ R)
    (k k' : ℕ)
    (hLower : 2 * (k : ℝ) - 2 - (T : ℝ) ≤ integerThresholdMeanScore T R k)
    (hUpper : integerThresholdMeanScore T R k ≤ 2 * (k : ℝ) - (T : ℝ)) :
    integerThresholdMeanScore T R k' ≤ integerThresholdMeanScore T R k := by
  let scoreMean := integerThresholdMeanScore T R k
  let p := fun j : Fin (T + 1) => (Nat.choose T j.val : ℝ)
  let s := fun j : Fin (T + 1) => 2 * (j.val : ℝ) - (T : ℝ)
  let a := fun l j => p j * integerThresholdLevelWeight R l j
  have hpt (j : Fin (T + 1)) : a k' j * (s j - scoreMean) ≤ a k j * (s j - scoreMean) := by
    by_cases h : k ≤ j.val
    · have hCast : (k : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h
      have hsign : 0 ≤ s j - scoreMean := by unfold s scoreMean; linarith only [hUpper, hCast]
      apply mul_le_mul_of_nonneg_right _ hsign
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simp only [integerThresholdLevelWeight, ite_eq_left h]
      split <;> linarith
    · have h' : j.val + 1 ≤ k := by omega
      have hCast : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h'
      have hsign : s j - scoreMean ≤ 0 := by unfold s scoreMean; linarith only [hLower, hCast]
      apply mul_le_mul_of_nonpos_right _ hsign
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simp only [integerThresholdLevelWeight, ite_eq_right h]
      split <;> linarith
  have hMoment (l : ℕ) : ∑ j, a l j * (s j - scoreMean) =
      integerThresholdLevelNumer T R l - integerThresholdLevelDenom T R l * scoreMean := by
    simp only [a, p, s, integerThresholdLevelNumer, integerThresholdLevelDenom, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul]
  have hs : (∑ j, a k' j * (s j - scoreMean)) ≤ ∑ j, a k j * (s j - scoreMean) :=
    Finset.sum_le_sum (fun j _ => hpt j)
  rw [hMoment, hMoment] at hs
  have hscoreMean : integerThresholdLevelNumer T R k = integerThresholdLevelDenom T R k * scoreMean := by
    symm
    rw [mul_comm]
    change integerThresholdLevelNumer T R k / integerThresholdLevelDenom T R k *
      integerThresholdLevelDenom T R k = integerThresholdLevelNumer T R k
    exact div_mul_cancel₀ _ (integerThresholdLevelDenom_pos hR k).ne'
  rw [hscoreMean, sub_self] at hs
  apply (div_le_iff₀ (integerThresholdLevelDenom_pos hR k')).2
  rw [mul_comm]
  exact sub_nonpos.mp hs

theorem integerThresholdMask_expect_score {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (f : ℝ → ℝ) :
    (∑ y : Row T, (integerThresholdMask T R hR k).weight y * f (cubeSignSum y)) =
      (∑ j : Fin (T + 1), (Nat.choose T j.val : ℝ) * integerThresholdLevelWeight R k j *
        f (2 * (j.val : ℝ) - (T : ℝ))) / integerThresholdLevelDenom T R k := by
  change (∑ y : Row T, integerThresholdRaw T R k (cubeSignSum y) /
    (∑ z : Row T, integerThresholdRaw T R k (cubeSignSum z)) * f (cubeSignSum y)) = _
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [cubeSignSum_sum_by_count (T := T) (fun u => integerThresholdRaw T R k u * f u),
    cubeSignSum_sum_by_count (T := T) (integerThresholdRaw T R k)]
  simp only [integerThresholdRaw_eq_level, integerThresholdLevelDenom, mul_assoc]

theorem integerThresholdMask_pureLDP {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    PureLDP (integerThresholdMask T (Real.exp ε) (Real.one_le_exp_iff.2 hε) k).channel ε := by
  let R := Real.exp ε
  have hR : 1 ≤ R := Real.one_le_exp_iff.2 hε
  let Z := ∑ z : Row T, integerThresholdRaw T R k (cubeSignSum z)
  have hZ : 0 < Z := integerThresholdRowDenom_pos hR k
  intro x x' y
  change integerThresholdRaw T R k (cubeSignSum (maskWith x y)) / Z ≤
    R * (integerThresholdRaw T R k (cubeSignSum (maskWith x' y)) / Z)
  apply (div_le_iff₀ hZ).2
  rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
  calc
    _ ≤ R := integerThresholdRaw_le_ratio hR _ _
    _ = R * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (integerThresholdRaw_ge_one hR _ _) (Real.exp_pos _).le

end Paper
