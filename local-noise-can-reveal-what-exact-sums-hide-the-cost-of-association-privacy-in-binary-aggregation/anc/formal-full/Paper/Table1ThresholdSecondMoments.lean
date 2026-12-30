import Paper.HalfCubeTableSecondMoments
import Paper.Table1ThresholdOptimal

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Paper

private def thresholdLevelTotal (T k : ℕ) (f : Fin (T+1) → ℤ) : ℤ :=
  ∑ j, if k ≤ j.val then (Nat.fast_choose T j.val : ℤ) * f j else 0

private def thresholdLevelScore (T : ℕ) (j : Fin (T+1)) : ℤ :=
  2 * (j.val : ℤ) - T

private def thresholdLevelSecondDefect (T : ℕ) (j : Fin (T+1)) : ℤ :=
  thresholdLevelScore T j ^ 2 - T

private theorem thresholdWeightedLevels_eq (T k : ℕ) (R : ℝ) (f : Fin (T+1) → ℤ) :
    (∑ j, (Nat.choose T j.val : ℝ) * integerThresholdLevelWeight R k j * (f j : ℝ)) =
      (thresholdLevelTotal T 0 f : ℝ) + (R - 1) * (thresholdLevelTotal T k f : ℝ) := by
  have castTotal (a : ℕ) : (thresholdLevelTotal T a f : ℝ) =
      ∑ j, if a ≤ j.val then (Nat.choose T j.val : ℝ) * (f j : ℝ) else 0 := by
    unfold thresholdLevelTotal
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : a ≤ j.val <;> simp [h, ← Nat.choose_eq_fast_choose]
  rw [castTotal 0, castTotal k]
  simp only [Nat.zero_le, ite_true, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : k ≤ j.val
  · simp only [integerThresholdLevelWeight, ite_eq_left h]
    ring
  · simp only [integerThresholdLevelWeight, ite_eq_right h, mul_one, mul_zero, add_zero]

private theorem thresholdSecondMomentDefect_scaled {T k : ℕ} {R : ℝ}
    (hR : 1 ≤ R) (t : Fin T)
    (hScore : thresholdLevelTotal T 0 (thresholdLevelScore T) = 0)
    (hSecond : thresholdLevelTotal T 0 (thresholdLevelSecondDefect T) = 0) :
    let q := integerThresholdMask T R hR k
    let M := (thresholdLevelTotal T k (fun _ => 1) : ℝ)
    let N := (thresholdLevelTotal T 0 (fun _ => 1) : ℝ)
    let S := (thresholdLevelTotal T k (thresholdLevelScore T) : ℝ)
    let J := (thresholdLevelTotal T k (thresholdLevelSecondDefect T) : ℝ)
    let Z := integerThresholdLevelDenom T R k
    ((∑ y, q.weight y * (cubeSignSum y ^ 2 - T)) -
      (T : ℝ) * (T - 1) * (q.gain t)^2) * ((T : ℝ) * Z^2) =
        (R - 1) * (T * J * N + (T * J * M - (T - 1) * S^2) * (R - 1)) := by
  let M := (thresholdLevelTotal T k (fun _ => 1) : ℝ)
  let N := (thresholdLevelTotal T 0 (fun _ => 1) : ℝ)
  let S := (thresholdLevelTotal T k (thresholdLevelScore T) : ℝ)
  let J := (thresholdLevelTotal T k (thresholdLevelSecondDefect T) : ℝ)
  let Z := integerThresholdLevelDenom T R k
  have hZ : 0 < Z := by
    unfold Z integerThresholdLevelDenom
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro j _
    apply mul_pos
    · exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)
    · unfold integerThresholdLevelWeight
      split <;> linarith
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt).ne'
  have hDen : Z = N + (R - 1) * M := by
    simpa only [Z, N, M, integerThresholdLevelDenom, Int.cast_one, mul_one] using
      thresholdWeightedLevels_eq T k R (fun _ => 1)
  have hNum : integerThresholdLevelNumer T R k = (R - 1) * S := by
    simpa only [integerThresholdLevelNumer, S, thresholdLevelScore, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, hScore, Int.cast_zero, zero_add] using
      thresholdWeightedLevels_eq T k R (thresholdLevelScore T)
  have hSq :
      (∑ j : Fin (T+1), (Nat.choose T j.val : ℝ) * integerThresholdLevelWeight R k j *
        ((2 * (j.val : ℝ) - T)^2 - T)) = (R - 1) * J := by
    simpa only [J, thresholdLevelSecondDefect, thresholdLevelScore, Int.cast_sub, Int.cast_pow,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hSecond, Int.cast_zero, zero_add] using
      thresholdWeightedLevels_eq T k R (thresholdLevelSecondDefect T)
  dsimp only
  rw [integerThresholdMask_expect_score hR k (fun u => u^2 - T)]
  rw [integerThresholdMask_gain_eq_meanScore, integerThresholdMeanScore, hNum, hSq]
  change (((R - 1) * J / Z) - (T : ℝ) * (T - 1) * (((R - 1) * S / Z) / T)^2) *
    ((T : ℝ) * Z^2) = (R - 1) * (T * J * N + (T * J * M - (T - 1) * S^2) * (R - 1))
  field_simp [hZ.ne', hT]
  rw [hDen]
  ring

private def table1SecondTail (i : Fin 6) : ℤ :=
  (![388960, 544544, 445536, 11615535373889016209787758507182530182400,
    19284440203708630072615146037824551865600, 15776943013925891208649828013244931756800] :
    Fin 6 → ℤ) i

private theorem table1SecondMomentCounts (i : Fin 6) :
    let c := table1ThresholdChoice i
    thresholdLevelTotal c.columns 0 (fun _ => 1) = (2 : ℤ)^c.columns ∧
      thresholdLevelTotal c.columns 0 (thresholdLevelScore c.columns) = 0 ∧
      thresholdLevelTotal c.columns 0 (thresholdLevelSecondDefect c.columns) = 0 ∧
      thresholdLevelTotal c.columns c.level (fun _ => 1) = (c.tailCount : ℤ) ∧
      thresholdLevelTotal c.columns c.level (thresholdLevelScore c.columns) = (c.scoreNumerator : ℤ) ∧
      thresholdLevelTotal c.columns c.level (thresholdLevelSecondDefect c.columns) = table1SecondTail i := by
  fin_cases i <;> decide +kernel

private theorem table1SecondMomentNumerator_ne (i : Fin 6) :
    let c := table1ThresholdChoice i
    let J := (table1SecondTail i : ℝ)
    (c.columns : ℝ) * J * 2^c.columns +
      ((c.columns : ℝ) * J * c.tailCount - (c.columns - 1 : ℝ) * (c.scoreNumerator : ℝ)^2) *
        (Real.exp c.budget - 1) ≠ 0 := by
  let c := table1ThresholdChoice i
  have hExp : (2.7182818283 : ℝ)^c.budget ≤ Real.exp (c.budget : ℝ) ∧
      Real.exp (c.budget : ℝ) ≤ (2.7182818286 : ℝ)^c.budget := by
    rw [show (c.budget : ℝ) = (c.budget : ℝ)*1 by ring, Real.exp_natCast_mul]
    exact ⟨pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _,
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _⟩
  dsimp only [c] at *
  fin_cases i <;> norm_num [table1ThresholdChoice, table1SecondTail] at hExp ⊢ <;>
    first | exact ne_of_lt (by linarith only [hExp.1, hExp.2])
          | exact ne_of_gt (by linarith only [hExp.1, hExp.2])

/-- Each optimal integer threshold used for the dimensions 17 and 129 in Appendix D.1
fails to match the second moments of its product law. -/
theorem table1_threshold_not_pairwise (i : Fin 6) :
    let c := table1ThresholdChoice i
    let q := tableThresholdMask c.columns c.budget c.level
    ∃ a b, a ≠ b ∧
      (∑ y, q.weight y * (sign (y a) * sign (y b))) ≠ q.gain a * q.gain b := by
  let c := table1ThresholdChoice i
  have hc : 0 < c.columns := by fin_cases i <;> decide +kernel
  have hb : (0 : ℝ) < c.budget := by fin_cases i <;> norm_num [c, table1ThresholdChoice]
  have hR : 1 ≤ Real.exp c.budget := Real.one_le_exp_iff.2 hb.le
  let t : Fin c.columns := ⟨0, hc⟩
  refine integerThreshold_pairMismatch_of_cubeSecondMoment hR c.level t ?_
  dsimp only
  intro hEq
  obtain ⟨hN, hScore, hSecond, hM, hS, hJ⟩ := table1SecondMomentCounts i
  have hScaled := thresholdSecondMomentDefect_scaled (k := c.level) hR t hScore hSecond
  dsimp only at hScaled
  change _ = _ at hScaled
  rw [hEq, sub_self, zero_mul, hN, hM, hS, hJ] at hScaled
  push_cast at hScaled
  exact (mul_ne_zero (sub_pos.mpr (Real.one_lt_exp_iff.2 hb)).ne'
    (table1SecondMomentNumerator_ne i)) hScaled.symm

end Paper
