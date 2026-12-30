import Paper.Cube

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

private noncomputable def parity (y : Row T) : ℝ := walshChar Finset.univ y

private theorem parity_sq (y : Row T) : parity y ^ 2 = 1 := by
  unfold parity walshChar
  rw [← Finset.prod_pow]
  have hb (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
  simp [hb]

private theorem parity_abs (y : Row T) : |parity y| = 1 := by
  calc
    _ = Real.sqrt (parity y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ = _ := by rw [parity_sq, Real.sqrt_one]

private theorem cardRows_pos : 0 < (Fintype.card (Row T) : ℝ) := by
  rw [cube_card, Nat.cast_pow, Nat.cast_ofNat]
  positivity

private theorem sum_sign (t : Fin T) : ∑ y : Row T, sign (y t) = 0 := by
  simpa only [walshChar_singleton, walshChar_empty, mul_one,
    ite_eq_right (Finset.singleton_nonempty t).ne_empty] using
    walshChar_orthogonal ({t} : Finset (Fin T)) ∅

private theorem sum_sign_sign (s t : Fin T) :
    ∑ y : Row T, sign (y s) * sign (y t) =
      if s = t then (Fintype.card (Row T) : ℝ) else 0 := by
  simpa only [walshChar_singleton, Finset.singleton_inj] using
    walshChar_orthogonal ({s} : Finset (Fin T)) {t}

private theorem sum_parity (hT : 3 ≤ T) : ∑ y : Row T, parity y = 0 := by
  have hneq : (Finset.univ : Finset (Fin T)) ≠ ∅ := by
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  simpa only [parity, walshChar_empty, mul_one, ite_eq_right hneq] using
    walshChar_orthogonal (Finset.univ : Finset (Fin T)) ∅

private theorem sum_parity_sign (hT : 3 ≤ T) (s : Fin T) :
    ∑ y : Row T, parity y * sign (y s) = 0 := by
  have hneq : (Finset.univ : Finset (Fin T)) ≠ {s} := by
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  simpa only [parity, walshChar_singleton, ite_eq_right hneq] using
    walshChar_orthogonal (Finset.univ : Finset (Fin T)) {s}

private theorem sum_parity_sign_sign (hT : 3 ≤ T) (s t : Fin T) :
    ∑ y : Row T, parity y * sign (y s) * sign (y t) = 0 := by
  classical
  have hex : ∃ r : Fin T, r ≠ s ∧ r ≠ t := by
    by_contra! h
    have hs : (Finset.univ : Finset (Fin T)) ⊆ {s, t} := by
      intro r _
      apply Finset.mem_insert.2
      by_cases hr : r = s
      · exact Or.inl hr
      · exact Or.inr (Finset.mem_singleton.2 (h r hr))
    have hc := (Finset.card_le_card hs).trans (Finset.card_insert_le s {t})
    simp at hc
    omega
  obtain ⟨r, hrs, hrt⟩ := hex
  let p (i : Fin T) (b : Bool) := sign b * (if i = s then sign b else 1) *
    (if i = t then sign b else 1)
  calc
    _ = ∑ y : Row T, ∏ i, p i (y i) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [p, Finset.prod_mul_distrib, Fintype.prod_ite_eq', parity, walshChar]
    _ = ∏ i, ∑ b, p i b := (Fintype.prod_sum p).symm
    _ = _ := Finset.prod_eq_zero (Finset.mem_univ r)
      (by norm_num [p, hrs, hrt, Fintype.sum_bool, sign])

private noncomputable def parityFactor (c : ℝ) (y : Row T) : ℝ := 1 + c * parity y

private noncomputable def linearFactor (η : ℝ) (x y : Row T) : ℝ :=
  1 + (η / (T : ℝ)) * ∑ i, sign (x i) * sign (y i)

/-- The parity-weighted calibrated channel density proposed in Appendix A.4. -/
noncomputable def parityChannelDensity (c η : ℝ) (x y : Row T) : ℝ :=
  parityFactor c y * linearFactor η x y

private theorem parityFactor_nonneg {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (y : Row T) :
    0 ≤ parityFactor c y := by
  have hy := (abs_le.mp (parity_abs y).le).1
  dsimp [parityFactor]
  nlinarith only [mul_nonneg hc.1 (show 0 ≤ parity y + 1 by linarith), hc.2]

private theorem linearFactor_bounds (hT : 3 ≤ T) {η : ℝ} (hη : 0 ≤ η) (x y : Row T) :
    1 - η ≤ linearFactor η x y ∧ linearFactor η x y ≤ 1 + η := by
  have hT' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have habs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  have hs : |∑ i, sign (x i) * sign (y i)| ≤ (T : ℝ) := by
    calc
      _ ≤ ∑ i, |sign (x i) * sign (y i)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp [abs_mul, habs, nsmul_eq_mul]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  unfold linearFactor
  constructor
  · have h := mul_le_mul_of_nonneg_left hlo (div_nonneg hη hT'.le)
    rw [mul_neg, div_mul_cancel₀ _ hT'.ne'] at h
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hhi (div_nonneg hη hT'.le)
    rw [div_mul_cancel₀ _ hT'.ne'] at h
    linarith only [h]

private theorem parityChannelDensity_expect (c η : ℝ) (x : Row T) (w : Row T → ℝ) :
    ∑ y, parityChannelDensity c η x y * w y =
      (∑ y, w y) + c * (∑ y, parity y * w y) +
        (η / (T : ℝ)) * ∑ i, sign (x i) *
          ((∑ y, sign (y i) * w y) + c * ∑ y, parity y * sign (y i) * w y) := by
  let v (i : Fin T) (y : Row T) :=
    sign (x i) * (sign (y i) * w y + c * (parity y * sign (y i) * w y))
  have hpoint (y : Row T) : parityChannelDensity c η x y * w y =
      w y + c * (parity y * w y) + (η / (T : ℝ)) * ∑ i, v i y := by
    have hsum : ∑ i, v i y =
        (∑ i, sign (x i) * sign (y i)) * (1 + c * parity y) * w y := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v]
      ring
    rw [hsum]
    unfold parityChannelDensity linearFactor parityFactor
    ring
  have hcomm : (∑ y, ∑ i, v i y) = ∑ i, ∑ y, v i y := Finset.sum_comm
  have hinner (i : Fin T) : ∑ y, v i y =
      sign (x i) * ((∑ y, sign (y i) * w y) + c * ∑ y, parity y * sign (y i) * w y) := by
    unfold v
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, hcomm, hinner]

private theorem parityChannelDensity_sum (hT : 3 ≤ T) (c η : ℝ) (x : Row T) :
    ∑ y, parityChannelDensity c η x y = (Fintype.card (Row T) : ℝ) := by
  simpa only [mul_one, sum_parity hT, sum_sign, sum_parity_sign hT, mul_zero,
    add_zero, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    using parityChannelDensity_expect c η x (fun _ => 1)

private theorem parityChannelDensity_mean (hT : 3 ≤ T) (c η : ℝ) (x : Row T) (t : Fin T) :
    ∑ y, parityChannelDensity c η x y * sign (y t) =
      (η / (T : ℝ)) * (sign (x t) * (Fintype.card (Row T) : ℝ)) := by
  rw [parityChannelDensity_expect]
  simp only [sum_sign, sum_parity_sign hT, sum_sign_sign, sum_parity_sign_sign hT,
    mul_zero, add_zero, zero_add, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

noncomputable def parityChannel (hT : 3 ≤ T) (c η : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) : Channel T where
  weight x y := parityChannelDensity c η x y / (Fintype.card (Row T) : ℝ)
  nonneg x y := div_nonneg (mul_nonneg (parityFactor_nonneg hc y)
    ((sub_nonneg.2 hη.2).trans (linearFactor_bounds hT hη.1 x y).1)) cardRows_pos.le
  mass x := by
    rw [← Finset.sum_div, parityChannelDensity_sum hT, div_self cardRows_pos.ne']

theorem parityChannel_calibrated (hT : 3 ≤ T) (c η : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hηpos : 0 < η) :
    Calibrated (parityChannel hT c η hc hη) (fun _ => η / (T : ℝ)) := by
  intro t
  have hT' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  refine ⟨div_pos hηpos hT', fun x => ?_⟩
  change (∑ y, parityChannelDensity c η x y / (Fintype.card (Row T) : ℝ) * sign (y t)) =
    (η / (T : ℝ)) * sign (x t)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, parityChannelDensity_mean hT]
  have hN : (Fintype.card (Row T) : ℝ) ≠ 0 := cardRows_pos.ne'
  field_simp

theorem parityChannel_pureLDP (hT : 3 ≤ T) (c η : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hbudget : η < (Real.exp ε - 1) / (Real.exp ε + 1)) :
    PureLDP (parityChannel hT c η hc hη) ε := by
  intro x x' y
  change parityChannelDensity c η x y / (Fintype.card (Row T) : ℝ) ≤
    Real.exp ε * (parityChannelDensity c η x' y / (Fintype.card (Row T) : ℝ))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ cardRows_pos.le
  have hp := parityFactor_nonneg hc y
  have hratio : 1 + η ≤ Real.exp ε * (1 - η) := by
    have hh := (lt_div_iff₀ (by positivity : 0 < Real.exp ε + 1)).1 hbudget
    linarith only [hh]
  unfold parityChannelDensity
  calc
    _ ≤ parityFactor c y * (1 + η) :=
      mul_le_mul_of_nonneg_left (linearFactor_bounds hT hη.1 x y).2 hp
    _ ≤ parityFactor c y * (Real.exp ε * (1 - η)) := mul_le_mul_of_nonneg_left hratio hp
    _ = Real.exp ε * (parityFactor c y * (1 - η)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (linearFactor_bounds hT hη.1 x' y).1 hp) (Real.exp_nonneg ε)

private theorem sum_parityChannelDensity_input (c η : ℝ) (y : Row T) :
    ∑ x, parityChannelDensity c η x y = (Fintype.card (Row T) : ℝ) * parityFactor c y := by
  have hsum : (∑ x : Row T, ∑ i, sign (x i) * sign (y i)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_sign, zero_mul, Finset.sum_const_zero]
  unfold parityChannelDensity linearFactor
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

theorem parityChannel_uniformOutputDensity (hT : 3 ≤ T) (c η : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) (y : Row T) :
    uniformOutputDensity (parityChannel hT c η hc hη) y = 1 + c * walshChar Finset.univ y := by
  unfold uniformOutputDensity uniformAverage
  change (Fintype.card (Row T) : ℝ) *
    ((∑ x, parityChannelDensity c η x y / (Fintype.card (Row T) : ℝ)) /
      (Fintype.card (Row T) : ℝ)) = parityFactor c y
  rw [← Finset.sum_div, sum_parityChannelDensity_input]
  have hN : (Fintype.card (Row T) : ℝ) ≠ 0 := cardRows_pos.ne'
  field_simp

theorem parityChannel_densityL2_le (hT : 3 ≤ T) (c η : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    densityL2 (parityChannel hT c η hc hη) ≤ Real.sqrt 2 := by
  unfold densityL2
  apply Real.sqrt_le_sqrt
  simp only [parityChannel_uniformOutputDensity]
  have hpoint (y : Row T) : (1 + c * parity y) ^ 2 =
      1 + (2 * c) * parity y + c ^ 2 := by
    calc
      _ = 1 + (2 * c) * parity y + c ^ 2 * parity y ^ 2 := by ring
      _ = _ := by rw [parity_sq, mul_one]
  change (∑ y : Row T, (1 + c * parity y) ^ 2) / (Fintype.card (Row T) : ℝ) ≤ 2
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, sum_parity hT, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  apply (div_le_iff₀ cardRows_pos).2
  have hcsq : c ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hc.1 (sub_nonneg.2 hc.2), hc.2]
  nlinarith only [mul_nonneg (cardRows_pos (T := T)).le (sub_nonneg.2 hcsq)]

theorem parityChannel_exists_low_density (hT : 3 ≤ T) (c η : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    ∃ y, uniformOutputDensity (parityChannel hT c η hc hη) y = 1 - c := by
  let t : Fin T := ⟨0, by omega⟩
  let y : Row T := fun i => decide (i ≠ t)
  refine ⟨y, ?_⟩
  have hy (i : Fin T) : sign (y i) = if i = t then -1 else 1 := by
    by_cases h : i = t <;> simp [y, h, sign]
  rw [parityChannel_uniformOutputDensity]
  simp only [walshChar, hy, Fintype.prod_ite_eq', mul_neg, mul_one, sub_eq_add_neg]

/-- For every positive proposed density floor, the parity construction meets
the second-moment bound and violates that floor. -/
theorem exists_parityChannel_low_density (hT : 3 ≤ T) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ Q : Channel T, ∃ μ, PureLDP Q ε ∧ Calibrated Q μ ∧ densityL2 Q ≤ Real.sqrt 2 ∧
      ∃ y, uniformOutputDensity Q y < γ := by
  let κ := (Real.exp ε - 1) / (Real.exp ε + 1)
  have hκpos : 0 < κ := div_pos (sub_pos.2 (Real.one_lt_exp_iff.2 hε)) (by positivity)
  have hκle : κ ≤ 1 := (div_le_one (by positivity : 0 < Real.exp ε + 1)).2 (by linarith)
  let η := κ / 2
  let c := 1 - min γ 1 / 2
  have hmpos : 0 < min γ 1 := lt_min hγ (by norm_num)
  have hmle : min γ 1 ≤ 1 := min_le_right _ _
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hηpos : 0 < η := by dsimp [η]; linarith
  have hηlt : η < κ := by dsimp [η]; linarith
  have hη : η ∈ Set.Icc (0 : ℝ) 1 := ⟨hηpos.le, hηlt.le.trans hκle⟩
  let Q := parityChannel hT c η hc hη
  refine ⟨Q, fun _ => η / (T : ℝ), parityChannel_pureLDP hT c η hc hη hηlt,
    parityChannel_calibrated hT c η hc hη hηpos, parityChannel_densityL2_le hT c η hc hη, ?_⟩
  obtain ⟨y, hy⟩ := parityChannel_exists_low_density hT c η hc hη
  refine ⟨y, ?_⟩
  change uniformOutputDensity (parityChannel hT c η hc hη) y < γ
  rw [hy]
  dsimp [c]
  linarith [min_le_left γ (1 : ℝ)]

end Paper
