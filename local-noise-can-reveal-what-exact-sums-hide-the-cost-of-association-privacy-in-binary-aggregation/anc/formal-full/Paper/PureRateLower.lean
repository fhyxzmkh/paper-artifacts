import Paper.IrregularScore
import Paper.Targets
import Paper.Decision

set_option autoImplicit false

namespace Paper

/-- The part of the rate lower bound that only needs the whole-row privacy budget.
It is uniform over the comparison between population size and dimension. -/
theorem jointRisk_dimension_lower_of_pureLDP (ε : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (n T : ℕ), N ≤ n → N ≤ T → ∀ Q : Channel T, PureLDP Q ε →
        c * min 1 ((T : ℝ) / n) ≤ jointRisk n Q := by
  let C := posteriorVarianceBound ε
  let K := 2 * C + 4 * Real.pi^2
  have hC : 0 ≤ C := by unfold C posteriorVarianceBound; positivity
  have hK : 0 < K := by
    unfold K
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hC)
      (mul_pos (by norm_num) (pow_pos Real.pi_pos 2))
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * K)
  let N := max 2 M
  refine ⟨1 / (16 * K), by positivity, N, le_max_left _ _, ?_⟩
  intro n T hn hT Q hQ
  have hnN : 2 ≤ n := (le_max_left _ _).trans hn
  have hTN : 2 ≤ T := (le_max_left _ _).trans hT
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hTR : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  let r := min 1 ((T : ℝ) / n)
  have hr : 0 < r := lt_min one_pos (div_pos hTR hnR)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrT : r ≤ (T : ℝ) / n := min_le_right _ _
  let a := Real.sqrt (r / 4)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha₂ : a^2 = r / 4 := Real.sq_sqrt (by positivity)
  have haHalf : a ≤ 1 / 2 := by
    apply (sq_le_sq₀ ha.le (by norm_num : (0 : ℝ) ≤ 1/2)).1
    rw [ha₂]
    linarith
  have haOne : a < 1 := haHalf.trans_lt (by norm_num)
  let info := (n : ℝ) * C / ((T : ℝ) * (1 - a)) + Real.pi^2 / a^2
  have hinfo : 0 < info := by
    unfold info
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg hnR.le hC) (mul_nonneg hTR.le (by linarith)))
      (div_pos (pow_pos Real.pi_pos 2) (pow_pos ha 2))
  have hi : info ≤ K / r := by
    have hsample : (n : ℝ) * C / ((T : ℝ) * (1 - a)) ≤ 2 * C / r := by
      apply (div_le_div_iff₀ (mul_pos hTR (by linarith : 0 < 1 - a)) hr).2
      have hscale : r * n ≤ T := (le_div_iff₀ hnR).1 hrT
      have hAna : (1 : ℝ) ≤ 2 * (1 - a) := by linarith
      calc
        _ = C * (r * n) := by ring
        _ ≤ C * T := mul_le_mul_of_nonneg_left hscale hC
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC hTR.le) (sub_nonneg.2 hAna)]
    have hprior : Real.pi^2 / a^2 = (4 * Real.pi^2) / r := by
      rw [ha₂]
      field_simp
    unfold info K
    rw [hprior, add_div]
    exact add_le_add hsample le_rfl
  have hInv : r / K ≤ info⁻¹ := by
    rw [← inv_div]
    exact inv_anti₀ hinfo hi
  have hnM : 4 * K ≤ (n : ℝ) := hM.trans (by exact_mod_cast (le_max_right 2 M).trans hn)
  have hTM : 4 * K ≤ (T : ℝ) := hM.trans (by exact_mod_cast (le_max_right 2 M).trans hT)
  have hNR : 4 * K ≤ (n : ℝ) * r := by
    unfold r
    by_cases h : (T : ℝ) / n ≤ 1
    · rw [min_eq_right h, mul_div_cancel₀ _ hnR.ne']
      exact hTM
    · rw [min_eq_left (le_of_not_ge h), mul_one]
      exact hnM
  have herror : 2 / (n : ℝ) ≤ r / (2 * K) := by
    exact (div_le_div_iff₀ hnR (mul_pos (by norm_num) hK)).2 (by linarith)
  have hp := jointRisk_local_prior_lower Q hQ
    (show 0 < n by omega) (show 0 < T by omega) ha haOne (ρ := 1) (by norm_num)
  change (info⁻¹ - (1 + (1 : ℝ)⁻¹) / (n : ℝ)) / (4 * (1 + 1)) ≤ jointRisk n Q at hp
  have hc : (1 / (16 * K)) * r ≤ (info⁻¹ - 2 / (n : ℝ)) / 8 := by
    have he : r / (2 * K) = (r / K) / 2 := by ring
    rw [he] at herror
    rw [show (1 / (16 * K)) * r = (r / K) / 16 from by ring]
    linarith
  exact hc.trans (by norm_num at hp; exact hp)

end Paper
