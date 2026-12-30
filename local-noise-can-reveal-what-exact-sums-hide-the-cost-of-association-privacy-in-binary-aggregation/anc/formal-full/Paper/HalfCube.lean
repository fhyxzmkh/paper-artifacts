import Paper.Cube
import Paper.Covariance

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def cubeSignSum (y : Row T) : ℝ := ∑ t, sign (y t)

private theorem cubeSignSum_ne_zero (hT : Odd T) (y : Row T) : cubeSignSum y ≠ 0 := by
  obtain ⟨r, hr⟩ := hT
  let x : Matrix T 1 := fun i _ => y i
  have hcast : cubeSignSum y = (signSums x 0 : ℝ) := by
    unfold cubeSignSum signSums
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    dsimp [x]
    by_cases h : y t = true <;> simp [h, sign]
  intro he
  rw [hcast] at he
  have he' : signSums x 0 = 0 := by exact_mod_cast he
  rw [signSums_eq_countPos] at he'
  omega

private def negateRow (y : Row T) : Row T := fun t => !y t

private theorem negateRow_involutive : Function.Involutive (@negateRow T) := by
  intro y
  funext t
  simp [negateRow]

private theorem sign_negateRow (y : Row T) (t : Fin T) :
    sign (negateRow y t) = -sign (y t) := by
  unfold negateRow
  cases y t <;> norm_num [sign]

private theorem cubeSignSum_negate (y : Row T) : cubeSignSum (negateRow y) = -cubeSignSum y := by
  simp only [cubeSignSum, sign_negateRow, Finset.sum_neg_distrib]

private noncomputable def halfCubeSide (y : Row T) : ℝ :=
  open scoped Classical in if 0 < cubeSignSum y then 1 else -1

private theorem halfCubeSide_negate (hT : Odd T) (y : Row T) :
    halfCubeSide (negateRow y) = -halfCubeSide y := by
  unfold halfCubeSide
  rw [cubeSignSum_negate]
  rcases lt_or_gt_of_ne (cubeSignSum_ne_zero hT y) with hy | hy
  · simp only [neg_pos.2 hy, ite_true, ite_eq_right (not_lt_of_ge hy.le), neg_neg]
  · simp only [ite_eq_left hy, ite_eq_right (not_lt_of_ge (neg_nonpos.2 hy.le))]

private theorem sum_halfCubeSide_mul_even (hT : Odd T) (f : Row T → ℝ)
    (hf : ∀ y, f (negateRow y) = f y) :
    ∑ y, halfCubeSide y * f y = 0 := by
  let p := negateRow_involutive.toPerm (f := @negateRow T)
  have h := Fintype.sum_equiv p
    (fun y => halfCubeSide (negateRow y) * f (negateRow y)) (fun y => halfCubeSide y * f y)
    (fun _ => rfl)
  simp only [halfCubeSide_negate hT, hf, neg_mul, Finset.sum_neg_distrib] at h
  linarith only [h]

noncomputable def halfCubeKappa (ε : ℝ) : ℝ := (Real.exp ε - 1) / (Real.exp ε + 1)

theorem halfCubeKappa_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ halfCubeKappa ε :=
  div_nonneg (sub_nonneg.2 (Real.one_le_exp_iff.2 hε)) (by positivity)

theorem halfCubeKappa_lt_one (ε : ℝ) : halfCubeKappa ε < 1 := by
  unfold halfCubeKappa
  apply (div_lt_one (by positivity : 0 < Real.exp ε + 1)).2
  linarith

private theorem halfCubeKappa_pos {ε : ℝ} (hε : 0 < ε) : 0 < halfCubeKappa ε :=
  div_pos (sub_pos.2 (Real.one_lt_exp_iff.2 hε)) (by positivity)

private theorem cardRows_pos : 0 < (Fintype.card (Row T) : ℝ) := by
  rw [cube_card, Nat.cast_pow, Nat.cast_ofNat]
  positivity

/-- The randomized half-cube response at an odd dimension. -/
noncomputable def halfCubeMask {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) : MaskLaw T where
  weight y := (1 + halfCubeKappa ε * halfCubeSide y) / (Fintype.card (Row T) : ℝ)
  nonneg y := by
    apply div_nonneg _ cardRows_pos.le
    unfold halfCubeSide
    split
    · linarith [halfCubeKappa_nonneg hε]
    · linarith [halfCubeKappa_lt_one ε]
  mass := by
    have hs := sum_halfCubeSide_mul_even hT (fun _ : Row T => 1) (fun _ => rfl)
    simp only [mul_one] at hs
    rw [← Finset.sum_div]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self cardRows_pos.ne'

theorem halfCubeMask_weight_bounds {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (y : Row T) :
    (1 - halfCubeKappa ε) / (Fintype.card (Row T) : ℝ) ≤ (halfCubeMask hε hT).weight y ∧
      (halfCubeMask hε hT).weight y ≤ (1 + halfCubeKappa ε) / (Fintype.card (Row T) : ℝ) := by
  change _ ≤ (1 + halfCubeKappa ε * halfCubeSide y) / (Fintype.card (Row T) : ℝ) ∧
      (1 + halfCubeKappa ε * halfCubeSide y) / (Fintype.card (Row T) : ℝ) ≤ _
  have hκ := halfCubeKappa_nonneg hε
  constructor
  all_goals
    apply div_le_div_of_nonneg_right _ cardRows_pos.le
    unfold halfCubeSide
    split <;> linarith only [hκ]

theorem halfCubeMask_pureLDP {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) :
    PureLDP (halfCubeMask hε hT).channel ε := by
  rw [MaskLaw.channel_pureLDP_iff]
  intro x y
  have hratio : 1 + halfCubeKappa ε = Real.exp ε * (1 - halfCubeKappa ε) := by
    unfold halfCubeKappa
    have hp : Real.exp ε + 1 ≠ 0 := by positivity
    field_simp
    ring
  calc
    _ ≤ (1 + halfCubeKappa ε) / (Fintype.card (Row T) : ℝ) :=
      (halfCubeMask_weight_bounds hε hT x).2
    _ = Real.exp ε * ((1 - halfCubeKappa ε) / (Fintype.card (Row T) : ℝ)) := by
      rw [hratio, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (halfCubeMask_weight_bounds hε hT y).1 (Real.exp_nonneg _)

theorem halfCubeMask_expect_even {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (f : Row T → ℝ) (hf : ∀ y, f (negateRow y) = f y) :
    ∑ y, (halfCubeMask hε hT).weight y * f y = uniformMean f := by
  change (∑ y, (1 + halfCubeKappa ε * halfCubeSide y) / (Fintype.card (Row T) : ℝ) * f y)
    = uniformMean f
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, add_mul, one_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_halfCubeSide_mul_even hT f hf, mul_zero,
    add_zero, uniformMean]

private theorem sum_sign_pair (s t : Fin T) :
    ∑ y : Row T, sign (y s) * sign (y t) =
      if s = t then (Fintype.card (Row T) : ℝ) else 0 := by
  simpa only [walshChar_singleton, Finset.singleton_inj] using
    walshChar_orthogonal ({s} : Finset (Fin T)) {t}

theorem halfCubeMask_second_moment {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (s t : Fin T) :
    ∑ y, (halfCubeMask hε hT).weight y * (sign (y s) * sign (y t)) =
      if s = t then 1 else 0 := by
  rw [halfCubeMask_expect_even hε hT _ (fun y => by simp [sign_negateRow])]
  unfold uniformMean
  rw [sum_sign_pair]
  split
  · exact div_self cardRows_pos.ne'
  · exact zero_div _

private theorem halfCubeSide_mul_sum_abs (y : Row T) :
    halfCubeSide y * cubeSignSum y = |cubeSignSum y| := by
  unfold halfCubeSide
  split
  · simp [abs_of_nonneg (le_of_lt ‹0 < cubeSignSum y›)]
  · simp [abs_of_nonpos (le_of_not_gt ‹¬ 0 < cubeSignSum y›)]

theorem halfCubeMask_meanSum {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) :
    ∑ y, (halfCubeMask hε hT).weight y * cubeSignSum y =
      halfCubeKappa ε * uniformMean (fun y : Row T => |cubeSignSum y|) := by
  have hzero : ∑ y : Row T, cubeSignSum y = 0 := by
    let p := negateRow_involutive.toPerm (f := @negateRow T)
    have h := Fintype.sum_equiv p (fun y => cubeSignSum (negateRow y)) cubeSignSum (fun _ => rfl)
    simp only [cubeSignSum_negate, Finset.sum_neg_distrib] at h
    linarith only [h]
  change (∑ y, (1 + halfCubeKappa ε * halfCubeSide y) / (Fintype.card (Row T) : ℝ) *
    cubeSignSum y) = _
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, add_mul, one_mul, mul_assoc,
    halfCubeSide_mul_sum_abs, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, zero_add,
    uniformMean, mul_div_assoc]

private def permuteRow (e : Equiv.Perm (Fin T)) : Equiv.Perm (Row T) where
  toFun y i := y (e i)
  invFun y i := y (e.symm i)
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

private theorem cubeSignSum_permute (e : Equiv.Perm (Fin T)) (y : Row T) :
    cubeSignSum (permuteRow e y) = cubeSignSum y := by
  unfold cubeSignSum
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem halfCubeMask_gain_eq {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (s t : Fin T) :
    (halfCubeMask hε hT).gain s = (halfCubeMask hε hT).gain t := by
  let e := Equiv.swap s t
  have hw (z : Row T) : (halfCubeMask hε hT).weight (permuteRow e z) =
      (halfCubeMask hε hT).weight z := by simp [halfCubeMask, halfCubeSide, cubeSignSum_permute]
  unfold MaskLaw.gain
  refine (Fintype.sum_equiv (permuteRow e) _ _ (fun y => ?_)).symm
  rw [hw]
  change _ = (halfCubeMask hε hT).weight y * sign (y (e s))
  simp [e]

theorem halfCubeMask_gain_formula {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (t : Fin T) :
    (halfCubeMask hε hT).gain t =
      halfCubeKappa ε * uniformMean (fun y : Row T => |cubeSignSum y|) / (T : ℝ) := by
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T from Nat.zero_lt_of_lt t.isLt)
  apply (eq_div_iff hTpos.ne').2
  calc
    _ = ∑ i, (halfCubeMask hε hT).gain i := by
      conv_rhs => enter [2, i]; rw [halfCubeMask_gain_eq hε hT i t]
      simp [nsmul_eq_mul, mul_comm]
    _ = ∑ y, (halfCubeMask hε hT).weight y * cubeSignSum y := by
      unfold MaskLaw.gain cubeSignSum
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := halfCubeMask_meanSum hε hT

theorem halfCubeMask_calibrated {ε : ℝ} (hε : 0 < ε) (hT : Odd T) :
    Calibrated (halfCubeMask hε.le hT).channel (halfCubeMask hε.le hT).gain := by
  apply (MaskLaw.channel_calibrated_iff _ _).2
  intro t
  refine ⟨?_, rfl⟩
  rw [halfCubeMask_gain_formula]
  have hs : 0 < ∑ y : Row T, |cubeSignSum y| := by
    apply Finset.sum_pos (s := Finset.univ)
    · exact fun y _ => abs_pos.2 (cubeSignSum_ne_zero hT y)
    · exact Finset.univ_nonempty
  exact div_pos (mul_pos (halfCubeKappa_pos hε) (div_pos hs cardRows_pos))
    (by exact_mod_cast (show 0 < T from Nat.zero_lt_of_lt t.isLt))

noncomputable def blockSignSum (V : Finset (Fin T)) (y : Row T) : ℝ := ∑ t ∈ V, sign (y t)

theorem halfCubeMask_block_mean {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) (V : Finset (Fin T)) :
    ∑ y, (halfCubeMask hε hT).weight y * blockSignSum V y =
      (V.card : ℝ) * (halfCubeMask hε hT).gain t := by
  have hterm (i : Fin T) :
      ∑ y, (halfCubeMask hε hT).weight y * sign (y i) = (halfCubeMask hε hT).gain t :=
    halfCubeMask_gain_eq hε hT i t
  simp only [blockSignSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hterm, Finset.sum_const, nsmul_eq_mul]

theorem halfCubeMask_block_second_moment {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (V W : Finset (Fin T)) :
    ∑ y, (halfCubeMask hε hT).weight y * (blockSignSum V y * blockSignSum W y) =
      (V ∩ W).card := by
  calc
    _ = ∑ i ∈ V, ∑ j ∈ W, ∑ y,
        (halfCubeMask hε hT).weight y * (sign (y i) * sign (y j)) := by
      have hs (y : Row T) :
          (halfCubeMask hε hT).weight y * (blockSignSum V y * blockSignSum W y) =
            ∑ i ∈ V, ∑ j ∈ W, (halfCubeMask hε hT).weight y * (sign (y i) * sign (y j)) := by
        unfold blockSignSum
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.mul_sum]
      simp only [hs]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i ∈ V, if i ∈ W then (1 : ℝ) else 0 := by
      simp only [halfCubeMask_second_moment hε hT, Finset.sum_ite_eq]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter, nsmul_eq_mul]

theorem halfCubeMask_block_covariance {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) (V W : Finset (Fin T)) :
    covariance (halfCubeMask hε hT).weight (blockSignSum V) (blockSignSum W) =
      ((V ∩ W).card : ℝ) - (V.card : ℝ) * W.card * (halfCubeMask hε hT).gain t ^ 2 := by
  change (∑ y, (halfCubeMask hε hT).weight y * (blockSignSum V y * blockSignSum W y)) -
    (∑ y, (halfCubeMask hε hT).weight y * blockSignSum V y) *
      (∑ y, (halfCubeMask hε hT).weight y * blockSignSum W y) = _
  rw [halfCubeMask_block_second_moment hε hT, halfCubeMask_block_mean hε hT t,
    halfCubeMask_block_mean hε hT t]
  ring

theorem halfCubeMask_block_covariance_disjoint {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) :
    covariance (halfCubeMask hε hT).weight (blockSignSum V) (blockSignSum W) =
      -((V.card : ℝ) * W.card * (halfCubeMask hε hT).gain t ^ 2) := by
  rw [halfCubeMask_block_covariance hε hT t, Finset.disjoint_iff_inter_eq_empty.1 hVW]
  simp

theorem halfCubeMask_block_variance {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) (V : Finset (Fin T)) :
    covariance (halfCubeMask hε hT).weight (blockSignSum V) (blockSignSum V) =
      (V.card : ℝ) - (V.card : ℝ) ^ 2 * (halfCubeMask hε hT).gain t ^ 2 := by
  rw [halfCubeMask_block_covariance hε hT t, Finset.inter_self]
  ring

private theorem uniformMean_cubeSignSum_sq (hT : Odd T) :
    uniformMean (fun y : Row T => cubeSignSum y ^ 2) = (T : ℝ) := by
  have h := halfCubeMask_block_second_moment (ε := 0) (le_refl 0) hT Finset.univ Finset.univ
  simpa only [halfCubeMask, halfCubeKappa, Real.exp_zero, sub_self, zero_div, zero_mul,
    add_zero, one_div_mul_eq_div, Finset.sum_div, Finset.inter_self, Finset.card_univ,
    Fintype.card_fin, blockSignSum, cubeSignSum, pow_two, uniformMean] using h

theorem halfCubeMask_gain_le {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (t : Fin T) :
    (halfCubeMask hε hT).gain t ≤ halfCubeKappa ε / Real.sqrt (T : ℝ) := by
  have hT' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T from Nat.zero_lt_of_lt t.isLt)
  have hN : 0 < (Fintype.card (Row T) : ℝ) := cardRows_pos
  have hsum : ∑ y : Row T, cubeSignSum y ^ 2 = (T : ℝ) * (Fintype.card (Row T) : ℝ) :=
    (div_eq_iff hN.ne').1 (uniformMean_cubeSignSum_sq hT)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Row T))
    (fun y => |cubeSignSum y|) (fun _ => 1)
  simp only [mul_one, sq_abs, hsum, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hCS
  have hm : uniformMean (fun y : Row T => |cubeSignSum y|) ≤ Real.sqrt (T : ℝ) := by
    apply (div_le_iff₀ hN).2
    rw [Real.sqrt_mul hT'.le, mul_assoc, ← sq, Real.sq_sqrt hN.le] at hCS
    exact hCS
  have hdiv : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
    apply (div_eq_div_iff hT'.ne' (Real.sqrt_pos.2 hT').ne').2
    simpa only [one_mul, pow_two] using Real.sq_sqrt hT'.le
  rw [halfCubeMask_gain_formula]
  calc
    _ ≤ (halfCubeKappa ε * Real.sqrt (T : ℝ)) / (T : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (halfCubeKappa_nonneg hε)) hT'.le
    _ = _ := by rw [mul_div_assoc, hdiv, mul_one_div]

theorem cubeSignSum_weighted_coordinate_eq (f : ℝ → ℝ) (s t : Fin T) :
    (∑ y : Row T, f (cubeSignSum y) * sign (y s)) =
      ∑ y : Row T, f (cubeSignSum y) * sign (y t) := by
  let e := Equiv.swap s t
  refine (Fintype.sum_equiv (permuteRow e) _ _ (fun y => ?_)).symm
  rw [cubeSignSum_permute]
  change _ = f (cubeSignSum y) * sign (y (e s))
  simp [e]

end Paper
