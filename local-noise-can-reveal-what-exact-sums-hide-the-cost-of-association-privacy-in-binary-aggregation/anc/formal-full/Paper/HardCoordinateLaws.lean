import Paper.HardCoordinateEnergy
import Paper.Irregular
import Paper.QuadraticSmoothing

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def tiltedOutputLaw (Q : Channel T) (t : Fin T) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : MaskLaw T where
  weight := tiltedOutputMass Q t θ
  nonneg := tiltedOutputMass_nonneg Q t hθ
  mass := tiltedOutputMass_sum Q t θ

theorem tiltedOutputLaw_density (Q : Channel T) (t : Fin T) (θ : ℝ)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (y : Row T) :
    (tiltedOutputLaw Q t θ hθ).density y =
      uniformOutputDensity Q y + θ * tiltedDensityDirection Q t y := by
  unfold tiltedOutputLaw MaskLaw.density tiltedOutputMass tiltedInputMass
  simp only
  have hc : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  have h (x : Row T) :
      ((Fintype.card (Row T) : ℝ) * ((1 + θ * sign (x t)) /
        (Fintype.card (Row T) : ℝ) * Q.weight x y)) =
      Q.weight x y + θ * Q.weight x y * sign (x t) := by
    field_simp
  rw [Finset.mul_sum]
  simp only [h, Finset.sum_add_distrib]
  have hU : uniformOutputDensity Q y = ∑ x, Q.weight x y := by
    unfold uniformOutputDensity uniformAverage
    exact mul_div_cancel₀ _ hc
  have hD : tiltedDensityDirection Q t y = ∑ x, Q.weight x y * sign (x t) := by
    unfold tiltedDensityDirection conditionalDensity uniformMean
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_div_cancel_left₀ _ hc
  rw [hU, hD]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem conditionalDensity_lower (Q : Channel T) {ε : ℝ} (hPriv : PureLDP Q ε)
    (x y : Row T) : uniformOutputDensity Q y / Real.exp ε ≤ conditionalDensity Q x y := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Row T))) (fun z _ => hPriv z x y)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold uniformOutputDensity uniformAverage conditionalDensity
  have hc : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  rw [mul_div_cancel₀ _ hc, div_le_iff₀ (Real.exp_pos _)]
  simpa only [mul_assoc, mul_left_comm (Real.exp ε), mul_comm (Q.weight x y) (Real.exp ε)] using h

theorem tiltedOutputLaw_density_bounds (Q : Channel T) {ε : ℝ} (hPriv : PureLDP Q ε)
    (t : Fin T) (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (y : Row T) :
    uniformOutputDensity Q y / Real.exp ε ≤ (tiltedOutputLaw Q t θ hθ).density y ∧
      (tiltedOutputLaw Q t θ hθ).density y ≤ Real.exp ε * uniformOutputDensity Q y := by
  have he : (tiltedOutputLaw Q t θ hθ).density y =
      ∑ x, tiltedInputMass t θ x * conditionalDensity Q x y := by
    unfold MaskLaw.density tiltedOutputLaw tiltedOutputMass conditionalDensity
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he]
  constructor
  · calc
      _ = ∑ x, tiltedInputMass t θ x * (uniformOutputDensity Q y / Real.exp ε) := by
        rw [← Finset.sum_mul, tiltedInputMass_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (conditionalDensity_lower Q hPriv x y)
          (tiltedInputMass_nonneg t hθ x)
  · calc
      _ ≤ ∑ x, tiltedInputMass t θ x * (Real.exp ε * uniformOutputDensity Q y) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (conditionalDensity_le Q ε hPriv x y)
            (tiltedInputMass_nonneg t hθ x)
      _ = _ := by rw [← Finset.sum_mul, tiltedInputMass_sum, one_mul]

private theorem walshCoeff_empty_eq_mean (f : Row T → ℝ) :
    walshCoeff f ∅ = uniformMean f := by
  simp [walshCoeff, rawWalsh, walshChar, uniformMean]

noncomputable def comparisonReportDensity (Q : Channel T) (t : Fin T) (a : ℝ) (y : Row T) : ℝ :=
  (1 + a * sign (y t)) * fairBitMarginal t (uniformOutputDensity Q) y

noncomputable def comparisonReportLaw (Q : Channel T) (t : Fin T) (a : ℝ) (ha : |a| ≤ 1) :
    MaskLaw T where
  weight y := comparisonReportDensity Q t a y / (Fintype.card (Row T) : ℝ)
  nonneg y := by
    have hP (v : Row T) : 0 ≤ uniformOutputDensity Q v :=
      mul_nonneg (Nat.cast_nonneg _) (uniformAverage_nonneg Q v)
    have hs : 0 ≤ 1 + a * sign (y t) := by
      rcases abs_le.mp ha with ⟨hℓ, hr⟩
      cases y t <;> simp [sign] <;> linarith
    exact div_nonneg (mul_nonneg hs (div_nonneg (add_nonneg (hP _) (hP _)) (by norm_num)))
      (Nat.cast_nonneg _)
  mass := by
    rw [← Finset.sum_div]
    change uniformMean (comparisonReportDensity Q t a) = 1
    rw [← walshCoeff_empty_eq_mean]
    change walshCoeff (fun y => (1 + a * sign (y t)) *
      fairBitMarginal t (uniformOutputDensity Q) y) ∅ = 1
    rw [walshCoeff_tilt_fairBitMarginal]
    simp

theorem comparisonReportLaw_density (Q : Channel T) (t : Fin T) (a : ℝ) (ha : |a| ≤ 1) (y : Row T) :
    (comparisonReportLaw Q t a ha).density y = comparisonReportDensity Q t a y := by
  have hc : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  unfold comparisonReportLaw MaskLaw.density
  exact mul_div_cancel₀ _ hc

end Paper
