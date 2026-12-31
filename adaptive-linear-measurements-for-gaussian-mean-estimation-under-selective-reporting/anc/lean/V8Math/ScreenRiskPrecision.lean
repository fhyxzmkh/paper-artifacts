import V8Math.ScreenCertifiedDesign

set_option autoImplicit false
namespace V8.RealModel.ScreenGrid.CheckedDesign

variable {n k r cap threshold : ℕ} (d : ScreenGrid.CheckedDesign n k r cap threshold)

theorem moment_part_lt {num den : ℕ} (hden : 0 < den) (hk : 0 < k) (hkn : k ≤ n)
    (h : d.config.envelope n k * den < (num:ℤ) * (100 * roundedEnvelopeDenominator n k)) :
    (d.config.envelope n k:ℝ)/(100*roundedEnvelopeDenominator n k) < (num:ℝ)/den := by
  have hPos : 0 < n+1-k := by omega
  have hGrid : 0 < gridDenominator := by decide
  have hScale : 0 < momentScale := by decide
  have hDivisor : 0 < (100*roundedEnvelopeDenominator n k:ℕ) := by
    unfold roundedEnvelopeDenominator roundedMeanDenominator
    positivity
  have hDivisor' : 0 < (100:ℝ)*roundedEnvelopeDenominator n k := by exact_mod_cast hDivisor
  have hden' : 0 < (den:ℝ) := by exact_mod_cast hden
  apply (div_lt_div_iff₀ hDivisor' hden').2
  exact_mod_cast h

theorem width_part_lt {num den : ℕ} (hden : 0 < den) (hk : 0 < k)
    (h : 101*d.widthPenalty*den < num*(100*widthPenaltyDenominator*k)) :
    (101/100:ℝ)*((d.widthPenalty:ℝ)/widthPenaltyDenominator)/k < (num:ℝ)/den := by
  have hWidth : 0 < widthPenaltyDenominator := by decide
  have hWidth' : 0 < (widthPenaltyDenominator:ℝ) := by exact_mod_cast hWidth
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hden' : 0 < (den:ℝ) := by exact_mod_cast hden
  have h' : (101:ℝ)*(d.widthPenalty:ℝ)*den < num*(100*(widthPenaltyDenominator:ℝ)*k) := by
    exact_mod_cast h
  field_simp
  nlinarith only [h']

theorem riskBound_lt_parts {a b : ℝ}
    (ha : (d.config.envelope n k:ℝ)/(100*roundedEnvelopeDenominator n k) < a)
    (hb : (101/100:ℝ)*((d.widthPenalty:ℝ)/widthPenaltyDenominator)/k < b) :
    d.riskBound < a+b+1/10^7 := by
  unfold riskBound
  linarith only [ha,hb]

end V8.RealModel.ScreenGrid.CheckedDesign
