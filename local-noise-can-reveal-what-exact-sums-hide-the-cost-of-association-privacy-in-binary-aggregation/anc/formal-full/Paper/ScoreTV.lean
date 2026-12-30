import Paper.Intro

set_option autoImplicit false

namespace Paper.Score

/-- Projection onto the localized parameter interval. -/
noncomputable def localizedClip (a x : ℝ) : ℝ := min a (max (-a) x)

theorem localizedClip_mem_Icc {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    localizedClip a x ∈ Set.Icc (-a) a :=
  ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

theorem localizedClip_square_error_le {a θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a) (x : ℝ) :
    (localizedClip a x - θ)^2 ≤ (x - θ)^2 := by
  have ha : 0 ≤ a := by linarith [hθ.1, hθ.2]
  apply sq_le_sq.mpr
  by_cases hlo : x ≤ -a
  · rw [localizedClip, max_eq_left hlo, min_eq_right (by linarith : -a ≤ a)]
    rw [abs_of_nonpos (by linarith [hθ.1] : -a - θ ≤ 0),
      abs_of_nonpos (by linarith [hθ.1] : x - θ ≤ 0)]
    linarith
  · rw [localizedClip, max_eq_right (le_of_not_ge hlo)]
    by_cases hhi : a ≤ x
    · rw [min_eq_left hhi, abs_of_nonneg (by linarith [hθ.2] : 0 ≤ a - θ),
        abs_of_nonneg (by linarith [hθ.2] : 0 ≤ x - θ)]
      linarith
    · rw [min_eq_right (le_of_not_ge hhi)]

theorem localizedClip_square_error_bdd {a θ : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Set.Icc (-a) a)
    (x : ℝ) : (localizedClip a x - θ)^2 ≤ 4 * a ^ 2 := by
  have h := localizedClip_mem_Icc ha x
  have hAbs : |localizedClip a x - θ| ≤ 2 * a := abs_le.mpr
    ⟨by linarith [h.1, hθ.2], by linarith [h.2, hθ.1]⟩
  have hs : (localizedClip a x - θ)^2 ≤ (2 * a)^2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ 2 * a)] using hAbs)
  nlinarith

/-- The bounded squared loss changes by at most its localized range times total variation. -/
theorem localized_square_risk_TV {α : Type*} [Fintype α]
    (p q d : α → ℝ) (hm : (∑ x, p x) = ∑ x, q x) {a θ : ℝ}
    (ha : 0 < a) (hθ : θ ∈ Set.Icc (-a) a) :
    |(∑ x, p x * (localizedClip a (d x) - θ)^2) -
      (∑ x, q x * (localizedClip a (d x) - θ)^2)| ≤ 4 * a^2 * TV p q := by
  let B := 4 * a^2
  let A (x : α) := (localizedClip a (d x) - θ)^2 / B
  have hB : 0 < B := by dsimp [B]; positivity
  have hA (x : α) : A x ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sq_nonneg _) hB.le, (div_le_one hB).mpr (localizedClip_square_error_bdd ha.le hθ (d x))⟩
  have he (r : α → ℝ) : acceptance r A = (∑ x, r x * (localizedClip a (d x) - θ)^2) / B := by
    simp only [acceptance, A, ← mul_div_assoc, Finset.sum_div]
  have h := abs_acceptance_sub_le_TV p q A hm hA
  rw [he, he, ← sub_div, abs_div, abs_of_pos hB] at h
  simpa only [mul_comm (TV p q) B] using (div_le_iff₀ hB).mp h

end Paper.Score
