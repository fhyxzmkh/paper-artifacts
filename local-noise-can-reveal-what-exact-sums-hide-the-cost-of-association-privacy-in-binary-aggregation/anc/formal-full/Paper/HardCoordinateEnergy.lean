import Paper.HardCoordinateWalsh

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem walshCoeff_uniformOutputDensity (Q : Channel T) (I : Finset (Fin T)) :
    walshCoeff (uniformOutputDensity Q) I =
      uniformMean (fun x => ∑ y, Q.weight x y * walshChar I y) := by
  unfold walshCoeff rawWalsh uniformMean
  congr 1
  unfold uniformOutputDensity uniformAverage
  have hcard : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  have hp (y : Row T) : (Fintype.card (Row T) : ℝ) * ((∑ x, Q.weight x y) /
      (Fintype.card (Row T) : ℝ)) = ∑ x, Q.weight x y := mul_div_cancel₀ _ hcard
  simp only [hp, Finset.sum_mul]
  exact Finset.sum_comm

theorem walshCoeff_tiltedDensityDirection (Q : Channel T) (t : Fin T) (I : Finset (Fin T)) :
    walshCoeff (tiltedDensityDirection Q t) I =
      uniformMean (fun x => (∑ y, Q.weight x y * walshChar I y) * sign (x t)) := by
  unfold walshCoeff rawWalsh tiltedDensityDirection uniformMean conditionalDensity
  congr 1
  have hcard : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  have hh (y : Row T) :
      ((∑ x : Row T, (Fintype.card (Row T) : ℝ) * Q.weight x y * sign (x t)) /
        (Fintype.card (Row T) : ℝ)) = ∑ x, Q.weight x y * sign (x t) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_div_cancel_left₀ _ hcard
  simp only [hh, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

@[simp] theorem walshCoeff_uniformOutputDensity_empty (Q : Channel T) :
    walshCoeff (uniformOutputDensity Q) ∅ = 1 := by
  rw [walshCoeff_uniformOutputDensity]
  simp [uniformMean, walshChar, Q.mass]

theorem walshCoeff_uniformOutputDensity_single (Q : Channel T) (μ : Fin T → ℝ)
    (hcal : Calibrated Q μ) (t : Fin T) :
    walshCoeff (uniformOutputDensity Q) {t} = 0 := by
  rw [walshCoeff_uniformOutputDensity]
  have he (x : Row T) : ∑ y, Q.weight x y * walshChar {t} y = μ t * sign (x t) := by
    simpa [walshChar] using (hcal t).2 x
  have hf := walshChar_orthogonal (∅ : Finset (Fin T)) {t}
  have h : (∅ : Finset (Fin T)) ≠ {t} := by simp
  simp [walshChar, h] at hf
  simp only [he, uniformMean, ← Finset.mul_sum, hf, mul_zero, zero_div]

theorem walshCoeff_tiltedDensityDirection_single (Q : Channel T) (μ : Fin T → ℝ)
    (hcal : Calibrated Q μ) (s t : Fin T) :
    walshCoeff (tiltedDensityDirection Q t) {s} = if s = t then μ t else 0 := by
  rw [walshCoeff_tiltedDensityDirection]
  have he (x : Row T) : ∑ y, Q.weight x y * walshChar {s} y = μ s * sign (x s) := by
    simpa [walshChar] using (hcal s).2 x
  have hf := walshChar_orthogonal ({s} : Finset (Fin T)) {t}
  simp only [walshChar, Finset.prod_singleton] at hf
  simp only [he, mul_assoc, uniformMean, ← Finset.mul_sum, hf, mul_ite, mul_zero]
  by_cases h : s = t
  · subst t
    have hcard : (Fintype.card (Row T) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
    simp only [ite_true, mul_div_cancel_right₀ _ hcard]
  · have hst : ({s} : Finset (Fin T)) ≠ {t} := by simpa using h
    simp [h, hst]

noncomputable def reportPairEnergy (p : Row T → ℝ) (t : Fin T) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = 2 ∧ t ∈ I),
    (walshCoeff p I)^2

theorem reportPairEnergy_sum_le (p : Row T → ℝ) :
    ∑ t, reportPairEnergy p t ≤ 2 * uniformMean (fun y => (p y)^2) := by
  classical
  unfold reportPairEnergy
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, ← walsh_parseval, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I _
  by_cases hI : I.card = 2
  · simp only [hI, true_and, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun t => t ∈ I) = I from by ext t; simp]
    simp [hI, nsmul_eq_mul]
  · simp [hI, sq_nonneg]

noncomputable def hardCoordinateEnergy (Q : Channel T) (t : Fin T) : ℝ :=
  reportPairEnergy (uniformOutputDensity Q) t +
    uniformMean (fun y => (tiltedDensityDirection Q t y)^2)

theorem hardCoordinateEnergy_nonneg (Q : Channel T) (t : Fin T) :
    0 ≤ hardCoordinateEnergy Q t := by
  apply add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold uniformMean
  positivity

theorem hardCoordinateEnergy_sum_le (Q : Channel T) (ε : ℝ) (h : PureLDP Q ε) :
    ∑ t, hardCoordinateEnergy Q t ≤
      (2 + Real.exp ε) * uniformMean (fun y => (uniformOutputDensity Q y)^2) := by
  unfold hardCoordinateEnergy
  rw [Finset.sum_add_distrib, add_mul]
  exact add_le_add (reportPairEnergy_sum_le _) (tiltedDensityDirection_total_energy Q ε h)

end Paper
