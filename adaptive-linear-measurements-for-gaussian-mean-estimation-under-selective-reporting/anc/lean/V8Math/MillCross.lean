import V8Math.MillTwoPower
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ} {τ u η : ℝ}
  {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def millCross (P Q : Measure ℝ) (B : J → Option I → ℝ) (r : Option I → ℝ) :=
  ∫ x, fitted (centerPair I P Q) (centerRead B) fairSign x * fairDir r x ∂centerPair I P Q

omit [Fintype J] in
theorem mill_cross_cs (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (B : J → Option I → ℝ) (r : Option I → ℝ) :
    |millCross P Q B r| ≤ √(signPower P Q B * axisPower P Q B r) := by
  have hf := fitted_lp (centerRead B) (fairSign_lp (centerInput I P) (centerInput I Q))
  have hg := fairDir_lp hp hq r
  have ht := forecast_test (centerRead_meas B) hg (forecast_meas _ _ _) hf
  have he : millCross P Q B r =
      ∫ x, fitted (centerPair I P Q) (centerRead B) fairSign x *
        fitted (centerPair I P Q) (centerRead B) (fairDir r) x ∂centerPair I P Q := ht
  have hz : 0 ≤ signPower P Q B := forecastPower_nonneg _ _ _
  rw [he,Real.sqrt_mul hz]
  exact integral_cauchy hf (fitted_lp _ hg)

theorem mill_cross_split (hs : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) (hp : CenterAlt P u η) (hq : CenterAlt Q u η) :
    millV B u τ * millCross P Q B (residualRow B none) =
    centerW (Fintype.card I) u τ * millCross P Q B (millAxis0 I τ) +
      millL B u τ * millCross P Q B (millAxis1 B u τ) := by
  let g := fitted (centerPair I P Q) (centerRead B) fairSign
  have hf : MemLp g 2 (centerPair I P Q) :=
    fitted_lp _ (fairSign_lp (centerInput I P) (centerInput I Q))
  have hi (r : Option I → ℝ) (v : ℝ) :
      Integrable (fun x => v*(g x*fairDir r x)) (centerPair I P Q) :=
    (hf.integrable_mul (fairDir_lp hp hq _)).const_mul v
  unfold millCross
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add (hi _ _) (hi _ _)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have h := congrArg (fun r => fairDir r x) (mill_split hs ho ht hu)
  simp only [fairDir,fairFeature,centerAxis,rowRead_add,rowRead_scale] at h
  simp only [fairDir,fairFeature,centerAxis]
  linear_combination g x * h

theorem mill_power_identity (hs : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) (hp : CenterAlt P u η) (hq : CenterAlt Q u η) :
    forecastPower (centerPair I P Q) (centerRead B) (millTarget B u τ) =
      signPower P Q B + millV B u τ^2 * axisPower P Q B (residualRow B none) +
      2*(centerW (Fintype.card I) u τ * millCross P Q B (millAxis0 I τ) +
        millL B u τ * millCross P Q B (millAxis1 B u τ)) := by
  rw [← mill_cross_split hs ho ht hu hp hq,← mul_assoc 2]
  exact forecastPower_add (centerRead_meas B) (fairSign_lp _ _)
    (fairDir_lp hp hq _) _

end
end V8.RealModel
