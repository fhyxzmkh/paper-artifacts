import Paper.FiniteRiskTable4Cap128
import Paper.FiniteRiskTable4Triple128

set_option autoImplicit false

namespace Paper

open ScalarRisk

private theorem ratio_of_risk_intervals {x y : ℝ}
    (hx : x ∈ Set.Icc 0.06623463172 0.06623465227)
    (hy : y ∈ Set.Icc 0.03548763257 0.03548765276) :
    x / y ∈ Set.Ioo 1.8655 1.8665 := by
  have hy₀ : 0 < y := (by norm_num : (0 : ℝ) < 0.03548763257).trans_le hy.1
  constructor
  · apply (lt_div_iff₀ hy₀).2
    calc
      (1.8655 : ℝ) * y ≤ 1.8655 * 0.03548765276 := mul_le_mul_of_nonneg_left hy.2 (by norm_num)
      _ < 0.06623463172 := by norm_num
      _ ≤ x := hx.1
  · apply (div_lt_iff₀ hy₀).2
    calc
      x ≤ 0.06623465227 := hx.2
      _ < 1.8665 * 0.03548763257 := by norm_num
      _ ≤ 1.8665 * y := mul_le_mul_of_nonneg_left hy.1 (by norm_num)

theorem table4_order3_threshold_ratio_128 (t : Fin 64) :
    let x := (frontierPosteriorRisks 128 (table4_order3_gain : ℝ)
      (integerPrior table4_triple_weights_128)).2
    let y := (frontierPosteriorRisks 128 ((tableThresholdMask 64 4 39).gain t)
      (integerPrior table4_cap_weights_128)).2
    x / y ∈ Set.Ioo 1.8655 1.8665 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := table4_triple_risk_128
  obtain ⟨h₅,h₆,h₇,h₈⟩ := table4_cap_risk_128 t
  exact ratio_of_risk_intervals ⟨h₁.trans (h₂.trans h₃),h₄⟩ ⟨h₅.trans (h₆.trans h₇),h₈⟩

end Paper

