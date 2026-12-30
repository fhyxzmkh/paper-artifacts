import Paper.FiniteRiskOrder3Table4
import Paper.FiniteRiskThreshold

set_option autoImplicit false

namespace Paper

open ScalarRisk

private theorem table4_ratio_32_of_intervals {x y : ℝ}
    (hx : x ∈ Set.Icc 0.16118664 0.16118667)
    (hy : y ∈ Set.Icc 0.10063584 0.10063587) :
    x / y ∈ Set.Ioo 1.6015 1.6025 := by
  have hy₀ : 0 < y := (by norm_num : (0 : ℝ) < 0.10063584).trans_le hy.1
  constructor
  · apply (lt_div_iff₀ hy₀).2
    calc
      (1.6015 : ℝ) * y ≤ 1.6015 * 0.10063587 := mul_le_mul_of_nonneg_left hy.2 (by norm_num)
      _ < 0.16118664 := by norm_num
      _ ≤ x := hx.1
  · apply (div_lt_iff₀ hy₀).2
    calc
      x ≤ 0.16118667 := hx.2
      _ < 1.6025 * 0.10063584 := by norm_num
      _ ≤ 1.6025 * y := mul_le_mul_of_nonneg_left hy.1 (by norm_num)

/-- The Table 4 ratio at n=32, calculated from the upper endpoints of the two Bayes
sandwiches at their original gains. -/
theorem table4_order3_threshold_ratio_32 (t : Fin 64) :
    let m := scalarMass 32 ((tableThresholdMask 64 4 39).gain t)
    let d := posteriorMean (fun r => (table4_threshold_prior_32 r : ℝ)) m
      (scalarTarget 32) (fun _ => 1 / 2)
    (frontierPosteriorRisks 32 (table4_order3_gain : ℝ) table4_order3_prior).2 /
      worstError m (scalarTarget 32) d ∈ Set.Ioo 1.6015 1.6025 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := table4_order3_risk_32
  obtain ⟨h₅,h₆,h₇,h₈⟩ := table4_threshold_RiskCertificate_32 t
  exact table4_ratio_32_of_intervals ⟨h₁.trans (h₂.trans h₃),h₄⟩
    ⟨h₅.trans (h₆.trans h₇),h₈⟩

end Paper

