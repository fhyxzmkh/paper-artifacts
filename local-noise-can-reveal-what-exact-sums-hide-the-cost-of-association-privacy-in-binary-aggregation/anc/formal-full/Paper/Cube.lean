import Paper.Experiment

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def walshChar (I : Finset (Fin T)) (y : Row T) : ℝ :=
  ∏ t ∈ I, sign (y t)

@[simp] theorem walshChar_empty (y : Row T) : walshChar ∅ y = 1 := by
  simp [walshChar]

@[simp] theorem walshChar_singleton (t : Fin T) (y : Row T) :
    walshChar {t} y = sign (y t) := by
  simp [walshChar]

private theorem walshChar_eq_prod_ite (I : Finset (Fin T)) (y : Row T) :
    walshChar I y = ∏ t, if t ∈ I then sign (y t) else 1 := by
  classical
  rw [← Finset.prod_filter]
  simp [walshChar]

theorem walshChar_sign_mul (I : Finset (Fin T)) (x y : Row T) :
    walshChar I (maskWith x y) = walshChar I x * walshChar I y := by
  simp [walshChar, sign_maskWith, Finset.prod_mul_distrib]

theorem cube_card (T : ℕ) : Fintype.card (Row T) = 2 ^ T := by
  simp [Row, ExactHiding.Row]

private theorem cube_card_ne_zero (T : ℕ) : (Fintype.card (Row T) : ℝ) ≠ 0 := by
  rw [cube_card, Nat.cast_pow, Nat.cast_ofNat]
  positivity

theorem walshChar_orthogonal (I J : Finset (Fin T)) :
    (∑ y : Row T, walshChar I y * walshChar J y) =
      if I = J then (Fintype.card (Row T) : ℝ) else 0 := by
  classical
  have ht (t : Fin T) : (∑ b : Bool, (if t ∈ I then sign b else 1) *
      (if t ∈ J then sign b else 1)) = if (t ∈ I ↔ t ∈ J) then 2 else 0 := by
    by_cases hi : t ∈ I <;> by_cases hj : t ∈ J <;> norm_num [Fintype.sum_bool, hi, hj, sign]
  simp only [walshChar_eq_prod_ite, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t (b : Bool) => (if t ∈ I then sign b else 1) *
    (if t ∈ J then sign b else 1))]
  simp only [ht]
  by_cases he : I = J
  · simp [he]
  · have hd : ∃ t, ¬ (t ∈ I ↔ t ∈ J) := by
      by_contra! hall
      exact he (Finset.ext hall)
    obtain ⟨t, ht⟩ := hd
    rw [ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

theorem walshChar_complete (x y : Row T) :
    (∑ I : Finset (Fin T), walshChar I x * walshChar I y) =
      if x = y then (Fintype.card (Row T) : ℝ) else 0 := by
  classical
  simp only [walshChar, ← Finset.prod_mul_distrib]
  have hprod := Fintype.prod_add (fun t : Fin T => sign (x t) * sign (y t)) (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at hprod
  rw [← hprod]
  by_cases he : x = y
  · subst y
    have ht (t : Fin T) : sign (x t) * sign (x t) + 1 = 2 := by
      cases x t <;> norm_num [sign]
    simp [ht]
  · have hd : ∃ t, x t ≠ y t := by
      by_contra! hall
      exact he (funext hall)
    obtain ⟨t, ht⟩ := hd
    rw [ite_eq_right he]
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    cases hx : x t <;> cases hy : y t <;> simp_all [sign]

noncomputable def uniformMean (f : Row T → ℝ) : ℝ :=
  (∑ y, f y) / (Fintype.card (Row T) : ℝ)

noncomputable def rawWalsh (f : Row T → ℝ) (I : Finset (Fin T)) : ℝ :=
  ∑ y, f y * walshChar I y

noncomputable def walshCoeff (f : Row T → ℝ) (I : Finset (Fin T)) : ℝ :=
  rawWalsh f I / (Fintype.card (Row T) : ℝ)

private theorem rawWalsh_inversion (f : Row T → ℝ) (x : Row T) :
    ∑ I, rawWalsh f I * walshChar I x = f x * (Fintype.card (Row T) : ℝ) := by
  classical
  unfold rawWalsh
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, walshChar_complete]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem walsh_inversion (f : Row T → ℝ) (x : Row T) :
    ∑ I, walshCoeff f I * walshChar I x = f x := by
  simp_rw [walshCoeff, div_mul_eq_mul_div, ← Finset.sum_div, rawWalsh_inversion]
  exact mul_div_cancel_right₀ _ (cube_card_ne_zero T)

theorem walsh_parseval (f : Row T → ℝ) :
    ∑ I, (walshCoeff f I) ^ 2 = uniformMean (fun y => (f y) ^ 2) := by
  calc
    ∑ I, (walshCoeff f I) ^ 2 = ∑ I,
        walshCoeff f I * (uniformMean (fun y => f y * walshChar I y)) := by
      simp only [pow_two, uniformMean, walshCoeff, rawWalsh]
    _ = (∑ I, ∑ y, f y * (walshCoeff f I * walshChar I y)) / (Fintype.card (Row T) : ℝ) := by
      simp only [uniformMean, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = uniformMean (fun y => (f y) ^ 2) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, walsh_inversion, uniformMean, pow_two]

end Paper