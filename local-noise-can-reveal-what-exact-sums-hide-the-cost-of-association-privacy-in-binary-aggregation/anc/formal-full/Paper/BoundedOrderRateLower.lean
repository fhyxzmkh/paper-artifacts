import Paper.PureRateLower
import Paper.Classes

set_option autoImplicit false

namespace Paper

theorem rateTarget_le_dimension_rate {n T : ℕ} (δ : ℝ)
    (h : momentOrder n T δ ≤ 256 ∨ n ≤ T) (hn : 0 < n) :
    rateTarget n T δ ≤ 256 * min 1 ((T : ℝ) / n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hT : 0 ≤ (T : ℝ) := Nat.cast_nonneg _
  by_cases hOrd : (T : ℝ) / n ≤ 1
  · rw [min_eq_right hOrd]
    unfold rateTarget
    rcases h with hJ | hNT
    · refine (min_le_right _ _).trans ?_
      calc
        _ ≤ ((T : ℝ) * 256) / n := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hT) hnR.le
        _ = _ := by ring
    · have h₁ : 1 ≤ (T : ℝ) / n := (le_div_iff₀ hnR).2 (by simpa only [one_mul] using (show (n : ℝ) ≤ T by exact_mod_cast hNT))
      exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge hOrd)]
    unfold rateTarget
    exact (min_le_left _ _).trans (by norm_num)

/-- The bounded-moment-order and dimension-above-population cases of the rate lower bound. -/
theorem boundedOrder_rate_lower (ε : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T → ∀ δ : ℝ,
      (momentOrder n T δ ≤ 256 ∨ n ≤ T) →
      ∀ Q : Channel T, PureLDP Q ε →
        c * rateTarget n T δ ≤ jointRisk n Q ∧
        c * rateTarget n T δ ≤ coordinateRisk n Q := by
  obtain ⟨c₀, hc₀, N, hN, hlower⟩ := jointRisk_dimension_lower_of_pureLDP ε
  refine ⟨c₀ / 256, div_pos hc₀ (by norm_num), N, hN, ?_⟩
  intro n T hn hT δ h Q hQ
  have hn' : 0 < n := by have := hN.trans hn; omega
  have hT' : 0 < T := by have := hN.trans hT; omega
  let _ : Nonempty (Fin T) := ⟨⟨0, hT'⟩⟩
  have hJ : c₀ / 256 * rateTarget n T δ ≤ jointRisk n Q := by
    refine (mul_le_mul_of_nonneg_left (rateTarget_le_dimension_rate δ h hn')
      (by positivity : 0 ≤ c₀ / 256)).trans ?_
    convert hlower n T hn hT Q hQ using 1
    ring
  exact ⟨hJ, hJ.trans (jointRisk_le_coordinateRisk n Q)⟩

end Paper
