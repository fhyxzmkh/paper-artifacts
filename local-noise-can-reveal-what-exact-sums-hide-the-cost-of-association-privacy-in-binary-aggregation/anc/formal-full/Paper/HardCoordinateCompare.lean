import Paper.HardCoordinateGap
import Paper.FairMixture

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem reportEnergy_of_regular (Q : Channel T) {γ B : ℝ} (hr : Regular Q γ B) :
    uniformMean (fun y => (uniformOutputDensity Q y)^2) ≤ B^2 := by
  have hp : 0 ≤ uniformMean (fun y => (uniformOutputDensity Q y)^2) := by unfold uniformMean; positivity
  have hs : Real.sqrt (uniformMean (fun y => (uniformOutputDensity Q y)^2)) ≤ B := hr.2
  have hB := (Real.sqrt_nonneg _).trans hs
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rwa [Real.sq_sqrt hp] at h

private theorem uniformMean_flipAt (t : Fin T) (f : Row T → ℝ) :
    uniformMean (fun y => f (flipAt t y)) = uniformMean f := by
  unfold uniformMean
  congr 1
  refine Fintype.sum_equiv (flipAtEquiv t) _ _ (fun _ => rfl)

private theorem hardComparison_density_energy (Q : Channel T) {ε γ B : ℝ}
    (hPriv : PureLDP Q ε) (hr : Regular Q γ B)
    (t : Fin T) (θ a : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (ha : |a| ≤ 1) :
    uniformMean (fun u =>
      ((tiltedOutputLaw Q t θ hθ).density u - (comparisonReportLaw Q t a ha).density u)^2) ≤
      (2 * (Real.exp ε)^2 + 8) * B^2 := by
  let f := (tiltedOutputLaw Q t θ hθ).density
  let g := (comparisonReportLaw Q t a ha).density
  let p := uniformOutputDensity Q
  have hp (y : Row T) : 0 ≤ p y :=
    mul_nonneg (Nat.cast_nonneg _) (uniformAverage_nonneg Q y)
  have hf (y : Row T) : (f y)^2 ≤ (Real.exp ε)^2 * (p y)^2 := by
    have he : 0 ≤ f y := mul_nonneg (Nat.cast_nonneg _) ((tiltedOutputLaw Q t θ hθ).nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ he (tiltedOutputLaw_density_bounds Q hPriv t θ hθ y).2 _
  have hg (y : Row T) : (g y)^2 ≤ 2 * (p y)^2 + 2 * (p (flipAt t y))^2 := by
    have he : 0 ≤ g y := mul_nonneg (Nat.cast_nonneg _) ((comparisonReportLaw Q t a ha).nonneg _)
    have hupper : g y ≤ p y + p (flipAt t y) := by
      unfold g
      rw [comparisonReportLaw_density]
      unfold comparisonReportDensity fairBitMarginal
      have hs : 1 + a * sign (y t) ≤ 2 := by
        rcases abs_le.mp ha with ⟨h₁, h₂⟩
        cases y t <;> simp [sign] <;> linarith
      calc
        _ ≤ 2 * ((p y + p (flipAt t y)) / 2) :=
          mul_le_mul_of_nonneg_right hs (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))
        _ = _ := by ring
    exact (pow_le_pow_left₀ he hupper 2).trans (by nlinarith [sq_nonneg (p y - p (flipAt t y))])
  have hPoint (y : Row T) : (f y - g y)^2 ≤
      (2 * (Real.exp ε)^2 + 4) * (p y)^2 + 4 * (p (flipAt t y))^2 := by
    nlinarith [hf y, hg y, sq_nonneg (f y + g y)]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Row T))) (fun y _ => hPoint y)
  have hm := div_le_div_of_nonneg_right h (Nat.cast_nonneg (Fintype.card (Row T)))
  change uniformMean (fun u => (f u - g u)^2) ≤ uniformMean
    (fun y => (2 * (Real.exp ε)^2 + 4) * (p y)^2 + 4 * (p (flipAt t y))^2) at hm
  simp only [uniformMean_add, uniformMean_const_mul] at hm
  have hflip : uniformMean (fun y => (p (flipAt t y))^2) = uniformMean (fun y => (p y)^2) :=
    uniformMean_flipAt t (fun y => (p y)^2)
  rw [hflip, ← add_mul] at hm
  convert hm.trans (mul_le_mul_of_nonneg_left (reportEnergy_of_regular Q hr)
    (show 0 ≤ (2 * Real.exp ε ^ 2 + 4) + 4 from by positivity)) using 1; ring

/-- The hard-coordinate smoothing estimate is uniform over the complete parameter interval. -/
theorem hardCoordinate_TV_bound {ε γ B : ℝ} (_hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {T : ℕ} (Q : Channel T)
      (μ : Fin T → ℝ) (_hPriv : PureLDP Q ε) (_hr : Regular Q γ B)
      (_hcal : Calibrated Q μ) (t : Fin T), hardCoordinateEnergy Q t ≤ 1 / 4 →
      ∀ θ : ℝ, ∀ _hθ : θ ∈ Set.Icc (-1 : ℝ) 1, ∀ hμθ : |θ * μ t| ≤ 1,
        TV (pushMass counts (fun u : Matrix n T => ∏ j, tiltedOutputMass Q t θ (u j)))
          (pushMass counts (fun u : Matrix n T => ∏ j, (comparisonReportLaw Q t (θ * μ t) hμθ).weight (u j))) ≤
            C * (Real.sqrt (hardCoordinateEnergy Q t) + (Real.sqrt n)⁻¹) := by
  let β := min (γ / Real.exp ε) (γ / 2)
  have hβ : 0 < β := lt_min (div_pos hγ (Real.exp_pos _)) (div_pos hγ (by norm_num))
  have hβ' : β < 1 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨A, hA, hSmooth⟩ := vectorSum_smoothing_quadratic β hβ hβ'
  let C₀ := Real.sqrt ((2 * (Real.exp ε)^2 + 8) * B^2)
  let C₁ := max 2 C₀
  have hC₁ : 0 < C₁ := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨A * C₁, mul_pos hA hC₁, ?_⟩
  intro n hn T Q μ hPriv hr hcal t ht θ hθ hμθ
  let q := tiltedOutputLaw Q t θ hθ
  let p := comparisonReportLaw Q t (θ * μ t) hμθ
  have hq (y : Row T) : β ≤ q.density y :=
    (min_le_left _ _).trans ((div_le_div_of_nonneg_right (hr.1 y) (Real.exp_nonneg _)).trans
      (tiltedOutputLaw_density_bounds Q hPriv t θ hθ y).1)
  have hμ : μ t ≤ 1 / 2 := by
    have he := (gain_sq_le_hardCoordinateEnergy Q μ hcal t).trans ht
    nlinarith [show 0 ≤ μ t from (hcal t).1.le]
  have hp (y : Row T) : β ≤ p.density y := by
    have ha : |θ * μ t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (hcal t).1.le]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr hθ) (hcal t).1.le).trans (by simpa using hμ)
    have hfactor : (1/2 : ℝ) ≤ 1 + (θ * μ t) * sign (y t) := by
      rcases abs_le.mp ha with ⟨hℓ, hᵣ⟩
      cases y t <;> simp [sign] <;> linarith
    have hP : γ ≤ fairBitMarginal t (uniformOutputDensity Q) y := by
      unfold fairBitMarginal
      linarith [hr.1 y, hr.1 (flipAt t y)]
    unfold p
    rw [comparisonReportLaw_density]
    unfold comparisonReportDensity
    exact (min_le_right _ _).trans (by
      have hf := mul_le_mul hfactor hP hγ.le ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hfactor)
      linarith)
  have H := hSmooth n hn q p hq hp (hardCoordinate_tilt_gap_first Q μ hcal t θ hθ hμθ)
  have hQ := Real.sqrt_le_sqrt (hardCoordinate_tilt_gap_quadratic Q μ hcal t θ hθ hμθ)
  change Real.sqrt (quadraticGapEnergy q p) ≤ Real.sqrt (2 * hardCoordinateEnergy Q t) at hQ
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))] at hQ
  have htwo : Real.sqrt 2 ≤ 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hQ' := hQ.trans (mul_le_mul_of_nonneg_right (htwo.trans (le_max_left 2 C₀)) (Real.sqrt_nonneg _))
  have hD := Real.sqrt_le_sqrt (hardComparison_density_energy Q hPriv hr t θ (θ * μ t) hθ hμθ)
  have hD' := hD.trans (le_max_right (2 : ℝ) C₀)
  refine H.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [mul_add]
  exact add_le_add hQ' (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hD' (inv_nonneg.mpr (Real.sqrt_nonneg _)))

end Paper
