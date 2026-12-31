import V8Math.GainBoundLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainCurvature (D : ℝ) := capBiasUnit^2*D^2

theorem gainCurvature_nonneg (D : ℝ) : 0 ≤ gainCurvature D := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem gain_bias_square_le {q I D C : ℝ} (hq : 0 ≤ q)
    (ha : gainCurvature D*q ≤ 2*I) (hc : 2*gainCurvature D+I^2 ≤ C) :
    gainBiasBound q I D^2 ≤ 1-2*I*q+C*q^2 := by
  have ht := mul_le_mul_of_nonneg_left ha (mul_nonneg (gainCurvature_nonneg D) (pow_nonneg hq 3))
  change (1-I*q+gainCurvature D*q^2)^2 ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_right hc (sq_nonneg q)]

theorem gain_curvature_limit :
    2*gainCurvature (3-capBiasUnit)+gainInfo^2 < 6.76 := by
  obtain ⟨_,h₁,h₂,h₃⟩ := biasUnit_bounds
  have h₄ := pow_le_pow_left₀ (show 0 ≤ 3-capBiasUnit by linarith)
    (show 3-capBiasUnit ≤ 3-0.79788456 by linarith) 2
  have h₅ := mul_le_mul h₁ h₄ (sq_nonneg _) (by norm_num)
  have h₆ := pow_le_pow_left₀ (show 0 ≤ gainInfo by linarith [gainInfo_bounds.1])
    gainInfo_bounds.2.le 2
  unfold gainCurvature
  linarith only [h₅,h₆]

theorem gain_limiting_bound {lam : ℝ} (hl : lam ∈ Ioc (0:ℝ) 0.01) :
    gainLimiting lam ≤ 1-gainInfo*lam/2+1.69*lam^2 := by
  have ha : gainCurvature (3-capBiasUnit)*(lam/2) ≤ 2*gainInfo := by
    have ht := mul_le_mul_of_nonneg_left hl.2 (gainCurvature_nonneg (3-capBiasUnit))
    linarith only [ht,gain_curvature_limit,sq_nonneg gainInfo,gainInfo_bounds.1]
  have hh := gain_bias_square_le (half_pos hl.1).le ha gain_curvature_limit.le
  unfold gainLimiting
  linarith only [hh]

theorem gain_strict_margin {lam : ℝ} (hl : lam ∈ Ioc (0:ℝ) 0.01) :
    gainLimiting lam < 1-signVariance*lam-0.0007*lam := by
  apply (gain_limiting_bound hl).trans_lt
  unfold gainInfo
  linarith only [mul_lt_mul_of_pos_right gainDelta_bounds.1 hl.1,
    mul_le_mul_of_nonneg_left hl.2 hl.1.le,hl.1]

theorem gain_extra_margin {lam : ℝ} (hl : lam ∈ Ioc (0:ℝ) 0.001) :
    gainLimiting lam < 1-1.04*signVariance*lam := by
  apply (gain_limiting_bound ⟨hl.1,hl.2.trans (by norm_num)⟩).trans_lt
  have hv : signVariance ≤ 0.36339 := by unfold signVariance;linarith [biasUnit_bounds.1]
  linarith only [mul_lt_mul_of_pos_right gainInfo_bounds.1 hl.1,
    mul_le_mul_of_nonneg_left hl.2 hl.1.le,mul_le_mul_of_nonneg_right hv hl.1.le,hl.1]

end
end V8.RealModel
