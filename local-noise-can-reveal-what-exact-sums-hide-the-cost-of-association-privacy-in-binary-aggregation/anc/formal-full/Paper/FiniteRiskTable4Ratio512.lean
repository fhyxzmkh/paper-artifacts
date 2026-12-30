import Paper.FiniteRiskC2_512_64_cap
import Paper.FiniteRiskC2_512_64_triple
import Paper.FiniteRiskOrder3Table4

set_option autoImplicit false

namespace Paper

open ScalarRisk

private theorem ratio_of_risk_intervals {x y : ℝ}
    (hx : x ∈ Set.Icc 0.02255466805 0.02255474052)
    (hy : y ∈ Set.Icc 0.01105357498 0.01105367322) :
    x / y ∈ Set.Ioo 2.0395 2.0405 := by
  have hy₀ : 0 < y := (by norm_num : (0 : ℝ) < 0.01105357498).trans_le hy.1
  constructor
  · apply (lt_div_iff₀ hy₀).2
    calc
      (2.0395 : ℝ) * y ≤ 2.0395 * 0.01105367322 := mul_le_mul_of_nonneg_left hy.2 (by norm_num)
      _ < 0.02255466805 := by norm_num
      _ ≤ x := hx.1
  · apply (div_lt_iff₀ hy₀).2
    calc
      x ≤ 0.02255474052 := hx.2
      _ < 2.0405 * 0.01105357498 := by norm_num
      _ ≤ 2.0405 * y := mul_le_mul_of_nonneg_left hy.1 (by norm_num)

/-- The ratio uses the upper risks of the checked third-order and threshold posterior rules. -/
theorem table4_order3_threshold_ratio_512 (t : Fin 64) :
    let x := (frontierPosteriorRisks 512 (table4_order3_gain : ℝ)
      (integerPrior c2PriorWeights_512_64_triple)).2
    let y := (frontierPosteriorRisks 512 ((tableThresholdMask 64 4 39).gain t)
      (integerPrior c2PriorWeights_512_64_cap)).2
    x / y ∈ Set.Ioo 2.0395 2.0405 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := c2Risk_512_64_triple
  obtain ⟨h₅,h₆,h₇,h₈⟩ := c2Risk_512_64_cap t
  exact ratio_of_risk_intervals ⟨h₁.trans (h₂.trans h₃),h₄⟩ ⟨h₅.trans (h₆.trans h₇),h₈⟩

end Paper

