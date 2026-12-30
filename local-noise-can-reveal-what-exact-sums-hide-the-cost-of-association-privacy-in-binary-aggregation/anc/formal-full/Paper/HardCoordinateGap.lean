import Paper.HardCoordinateLaws

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem gain_sq_le_hardCoordinateEnergy (Q : Channel T) (μ : Fin T → ℝ)
    (hcal : Calibrated Q μ) (t : Fin T) : (μ t)^2 ≤ hardCoordinateEnergy Q t := by
  have hd : (μ t)^2 ≤ uniformMean (fun y => (tiltedDensityDirection Q t y)^2) := by
    rw [← walsh_parseval]
    have he := Finset.single_le_sum (s := (Finset.univ : Finset (Finset (Fin T))))
      (f := fun I => (walshCoeff (tiltedDensityDirection Q t) I)^2)
      (fun I _ => sq_nonneg _) (Finset.mem_univ ({t} : Finset (Fin T)))
    simpa [walshCoeff_tiltedDensityDirection_single Q μ hcal] using he
  unfold hardCoordinateEnergy
  exact hd.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem walshCoeff_affineSum (f g : Row T → ℝ) (x : ℝ) (I : Finset (Fin T)) :
    walshCoeff (fun u => f u + x * g u) I = walshCoeff f I + x * walshCoeff g I := by
  simp only [walshCoeff, rawWalsh, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, add_div, mul_div_assoc]

private theorem walshGap_tilt_comparison (Q : Channel T) (μ : Fin T → ℝ) (t : Fin T)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hμθ : |θ * μ t| ≤ 1) (I : Finset (Fin T)) :
    walshGap (tiltedOutputLaw Q t θ hθ) (comparisonReportLaw Q t (θ * μ t) hμθ) I =
      walshCoeff (uniformOutputDensity Q) I + θ * walshCoeff (tiltedDensityDirection Q t) I -
        (if t ∈ I then θ * μ t * walshCoeff (uniformOutputDensity Q) (I.erase t)
          else walshCoeff (uniformOutputDensity Q) I) := by
  rw [walshGap_eq_moment_sub, ← MaskLaw.walshCoeff_density, ← MaskLaw.walshCoeff_density]
  have hF : (tiltedOutputLaw Q t θ hθ).density =
      fun y => uniformOutputDensity Q y + θ * tiltedDensityDirection Q t y :=
    funext (tiltedOutputLaw_density Q t θ hθ)
  have hG : (comparisonReportLaw Q t (θ * μ t) hμθ).density =
      fun y => (1 + (θ * μ t) * sign (y t)) * fairBitMarginal t (uniformOutputDensity Q) y :=
    funext (comparisonReportLaw_density Q t (θ * μ t) hμθ)
  rw [hF, hG, walshCoeff_affineSum, walshCoeff_tilt_fairBitMarginal]

theorem hardCoordinate_tilt_gap_first (Q : Channel T) (μ : Fin T → ℝ)
    (hcal : Calibrated Q μ) (t : Fin T) (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hμθ : |θ * μ t| ≤ 1) (I : Finset (Fin T)) (hI : I.card = 1) :
    walshGap (tiltedOutputLaw Q t θ hθ) (comparisonReportLaw Q t (θ * μ t) hμθ) I = 0 := by
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 hI
  rw [walshGap_tilt_comparison]
  simp only [walshCoeff_uniformOutputDensity_single Q μ hcal, walshCoeff_tiltedDensityDirection_single Q μ hcal]
  by_cases hst : s = t
  · subst s
    simp
  · have hts : t ≠ s := fun h => hst h.symm
    simp [hst, hts]

theorem hardCoordinate_tilt_gap_quadratic (Q : Channel T) (μ : Fin T → ℝ)
    (hcal : Calibrated Q μ) (t : Fin T) (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (hμθ : |θ * μ t| ≤ 1) :
    quadraticGapEnergy (tiltedOutputLaw Q t θ hθ) (comparisonReportLaw Q t (θ * μ t) hμθ) ≤
      2 * hardCoordinateEnergy Q t := by
  classical
  have hθ' : θ^2 ≤ 1 := by
    have ha : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    have hb : 0 ≤ 1 + θ := by linarith [hθ.1]
    nlinarith [mul_nonneg ha hb]
  unfold quadraticGapEnergy hardCoordinateEnergy reportPairEnergy
  rw [← walsh_parseval, mul_add, Finset.mul_sum, Finset.mul_sum]
  let p := uniformOutputDensity Q
  let d := tiltedDensityDirection Q t
  let S := (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = 2)
  calc
    _ ≤ ∑ I ∈ S, (2 * (if t ∈ I then (walshCoeff p I)^2 else 0) +
        2 * (walshCoeff d I)^2) := by
      apply Finset.sum_le_sum
      intro I hI
      rw [walshGap_tilt_comparison]
      have ht : (θ * walshCoeff d I)^2 ≤ (walshCoeff d I)^2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) hθ'
      by_cases h : t ∈ I
      · rw [ite_eq_left h, ite_eq_left h]
        have hc : (I.erase t).card = 1 := by
          rw [Finset.card_erase_of_mem h, (Finset.mem_filter.mp hI).2]
        obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hc
        rw [hs, walshCoeff_uniformOutputDensity_single Q μ hcal, mul_zero, sub_zero]
        nlinarith [sq_nonneg (walshCoeff p I - θ * walshCoeff d I)]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_add, add_sub_cancel_left]
        exact ht.trans (by nlinarith [sq_nonneg (walshCoeff d I)])
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have he : (∑ I ∈ S, if t ∈ I then (walshCoeff p I)^2 else 0) =
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = 2 ∧ t ∈ I),
            (walshCoeff p I)^2 := by
        rw [← Finset.sum_filter, Finset.filter_filter]
      rw [he, ← Finset.mul_sum (s := Finset.univ.filter (fun I : Finset (Fin T) => I.card = 2 ∧ t ∈ I))]
      apply add_le_add_right
      calc
        _ ≤ ∑ I : Finset (Fin T), 2 * (walshCoeff d I)^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun I _ _ => by positivity)
        _ = _ := rfl

end Paper
