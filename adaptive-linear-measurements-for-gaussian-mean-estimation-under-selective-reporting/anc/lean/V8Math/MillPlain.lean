import V8Math.MillRisk
import V8Math.ForecastPower
import V8Math.CenterMinimax

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {u η τ : ℝ} {B : J → Option I → ℝ} {m : ℕ}
    {ψ : (J → ℝ) → ℝ}

theorem mill_posterior_plain (ho : OrthoRows B) (hv : leverage B none < 1)
    (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (he : 0 ≤ η) (τ : ℝ) :
    forecastPower (centerPair I P Q) (centerRead B) (millTarget B u τ) ≤
      (1+millV B u τ^2)*(2*(Fintype.card J*η)) := by
  have ht := forecastPower_cs (centerRead B) (fairSign_lp (centerInput I P) (centerInput I Q))
    (fairDir_lp hp hq (residualRow B none)) (millV B u τ)
  exact ht.trans (mul_le_mul_of_nonneg_left (mill_joint_one ho hv hp hq he) (by positivity))

theorem mill_plain_bound (ho : OrthoRows B) (hs : CenterSpace τ B) (hm : Fintype.card J ≤ m)
    (hu : 0 < u) (ht : 0 < τ) (he : 0 ≤ η) (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (hc : 0 ≤ 1-u^2-2*(m*η)) (mψ : Measurable ψ) (bψ : ∀ z, ψ z ∈ Icc (-1:ℝ) 1) :
    u^2*(1-2*(m*η))+(1-u^2-2*(m*η))/(Fintype.card I+1/τ^2) ≤
      (centerRisk B τ u ψ P+centerRisk B τ (-u) ψ Q)/2 := by
  have hv := hs.available ho
  have hb := mill_risk ho hv hu ht.le hp hq mψ bψ
  have hh := mill_posterior_plain ho hv hp hq he τ
  have hw : centerW (Fintype.card I) u τ ≤ millV B u τ := centerW_le hs ho ht hu
  have hx := pow_le_pow_left₀ (centerW_nonneg _ hu _) hw 2
  have hr : (Fintype.card J:ℝ) ≤ m := by exact_mod_cast hm
  have hy := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr he)
    (show 0 ≤ 1+millV B u τ^2 by positivity)
  have hl : 1-2*(m*η)+(1-u^2-2*(m*η))*centerW (Fintype.card I) u τ^2 ≤
      (centerRisk B τ u ψ P+centerRisk B τ (-u) ψ Q)/2/u^2 := by
    linarith only [hb,hh,hy,mul_le_mul_of_nonneg_left hx hc]
  have h₀ : centerW (Fintype.card I) u τ^2*u^2 = 1/(Fintype.card I+1/τ^2) := by
    rw [centerW,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  rw [le_div_iff₀ (pow_pos hu _)] at hl
  rw [add_mul,mul_comm (1-2*(m*η)),mul_assoc (1-u^2-2*(m*η)),h₀,mul_one_div] at hl
  exact hl

end
end V8.RealModel
