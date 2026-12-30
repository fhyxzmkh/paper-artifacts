import Paper.FiniteRiskC2_1024_64_cap
import Paper.FiniteRiskC2_1024_64_triple
import Paper.FiniteRiskOrder3Table4

set_option autoImplicit false

namespace Paper

open ScalarRisk

private theorem ratio_of_risk_intervals {x y : ℝ}
    (hx : x ∈ Set.Icc 0.01246183972 0.01246190805)
    (hy : y ∈ Set.Icc 0.00591260251 0.00591266717) :
    x / y ∈ Set.Ioo 2.1075 2.1085 := by
  have hy₀ : 0 < y := (by norm_num : (0 : ℝ) < 0.00591260251).trans_le hy.1
  constructor
  · apply (lt_div_iff₀ hy₀).2
    calc
      (2.1075 : ℝ) * y ≤ 2.1075 * 0.00591266717 := mul_le_mul_of_nonneg_left hy.2 (by norm_num)
      _ < 0.01246183972 := by norm_num
      _ ≤ x := hx.1
  · apply (div_lt_iff₀ hy₀).2
    calc
      x ≤ 0.01246190805 := hx.2
      _ < 2.1085 * 0.00591260251 := by norm_num
      _ ≤ 2.1085 * y := mul_le_mul_of_nonneg_left hy.1 (by norm_num)

/-- The ratio uses the upper risks of the checked third-order and threshold posterior rules. -/
theorem table4_order3_threshold_ratio_1024 (t : Fin 64) :
    let x := (frontierPosteriorRisks 1024 (table4_order3_gain : ℝ)
      (integerPrior c2PriorWeights_1024_64_triple)).2
    let y := (frontierPosteriorRisks 1024 ((tableThresholdMask 64 4 39).gain t)
      (integerPrior c2PriorWeights_1024_64_cap)).2
    x / y ∈ Set.Ioo 2.1075 2.1085 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := c2Risk_1024_64_triple
  obtain ⟨h₅,h₆,h₇,h₈⟩ := c2Risk_1024_64_cap t
  exact ratio_of_risk_intervals ⟨h₁.trans (h₂.trans h₃),h₄⟩ ⟨h₅.trans (h₆.trans h₇),h₈⟩

end Paper

