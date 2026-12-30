import Paper.FiniteRiskTable4Ratio
import Paper.FiniteRiskTable4Ratio128
import Paper.FiniteRiskTable4Ratio512
import Paper.FiniteRiskTable4Ratio1024

set_option autoImplicit false

namespace Paper

open ScalarRisk

private theorem minimax_ratio_of_bounds {n : ℕ} {numeratorGain denominatorGain : ℝ}
    {numeratorPrior denominatorPrior : Fin (n + 1) → ℚ}
    {numeratorLower numeratorUpper denominatorLower denominatorUpper lower upper : ℝ}
    (numerator : FrontierRiskBounds n numeratorGain numeratorPrior numeratorLower numeratorUpper)
    (denominator : FrontierRiskBounds n denominatorGain denominatorPrior denominatorLower denominatorUpper)
    (denominatorPositive : 0 < denominatorLower)
    (lowerNonnegative : 0 ≤ lower) (upperNonnegative : 0 ≤ upper)
    (lowerMargin : lower * denominatorUpper < numeratorLower)
    (upperMargin : numeratorUpper < upper * denominatorLower) :
    Rn n numeratorGain / Rn n denominatorGain ∈ Set.Ioo lower upper := by
  obtain ⟨nBayes, nMinimaxLower, nMinimaxUpper, nWorst⟩ := numerator
  obtain ⟨dBayes, dMinimaxLower, dMinimaxUpper, dWorst⟩ := denominator
  have denominatorPos : 0 < Rn n denominatorGain :=
    denominatorPositive.trans_le (dBayes.trans dMinimaxLower)
  constructor
  · apply (lt_div_iff₀ denominatorPos).2
    calc
      lower * Rn n denominatorGain ≤ lower * denominatorUpper :=
        mul_le_mul_of_nonneg_left (dMinimaxUpper.trans dWorst) lowerNonnegative
      _ < numeratorLower := lowerMargin
      _ ≤ Rn n numeratorGain := nBayes.trans nMinimaxLower
  · apply (div_lt_iff₀ denominatorPos).2
    calc
      Rn n numeratorGain ≤ numeratorUpper := nMinimaxUpper.trans nWorst
      _ < upper * denominatorLower := upperMargin
      _ ≤ upper * Rn n denominatorGain :=
        mul_le_mul_of_nonneg_left (dBayes.trans dMinimaxLower) upperNonnegative

theorem table4_order3_threshold_minimax_ratio_32 (t : Fin 64) :
    Rn 32 (table4_order3_gain : ℝ) / Rn 32 ((tableThresholdMask 64 4 39).gain t) ∈
      Set.Ioo 1.6015 1.6025 :=
  minimax_ratio_of_bounds table4_order3_risk_32 (table4_threshold_RiskCertificate_32 t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem table4_order3_threshold_minimax_ratio_128 (t : Fin 64) :
    Rn 128 (table4_order3_gain : ℝ) / Rn 128 ((tableThresholdMask 64 4 39).gain t) ∈
      Set.Ioo 1.8655 1.8665 :=
  minimax_ratio_of_bounds table4_triple_risk_128 (table4_cap_risk_128 t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem table4_order3_threshold_minimax_ratio_512 (t : Fin 64) :
    Rn 512 (table4_order3_gain : ℝ) / Rn 512 ((tableThresholdMask 64 4 39).gain t) ∈
      Set.Ioo 2.0395 2.0405 :=
  minimax_ratio_of_bounds c2Risk_512_64_triple (c2Risk_512_64_cap t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem table4_order3_threshold_minimax_ratio_1024 (t : Fin 64) :
    Rn 1024 (table4_order3_gain : ℝ) / Rn 1024 ((tableThresholdMask 64 4 39).gain t) ∈
      Set.Ioo 2.1075 2.1085 :=
  minimax_ratio_of_bounds c2Risk_1024_64_triple (c2Risk_1024_64_cap t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Paper
