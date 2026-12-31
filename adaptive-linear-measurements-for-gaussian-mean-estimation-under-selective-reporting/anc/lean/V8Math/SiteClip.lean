import V8Math.SiteError
import V8Math.ComplexPairRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε μ : ℝ} {P : Measure ℝ} {h : ℝ → ℝ}

theorem clippedSiteMSE_eq [IsProbabilityMeasure P] (hp : PilotBand n ε)
    (hh : BandShape h) (hm : MeasurePreserving (fun x => x-μ) P (shapeLaw ε h)) :
    clippedSiteMSE n ε μ P = ∫ p, splitLoss n ε μ p ∂splitLaw n ε h := by
  let _ := hh.prob hp.unit
  rw [preserved_integral (capInputs_law hm n) (splitLoss_meas _ _ _)]
  simp only [clippedSiteMSE,site_estimate hp μ,splitLoss]

theorem splitLoss_int {X : Type} [MeasurableSpace X] {Q : Measure X} [IsFiniteMeasure Q]
    {f : X → SplitData n} (mf : Measurable f) (hμ : μ ∈ Icc (-1:ℝ) 1) (ε : ℝ) :
    Integrable (fun x => splitLoss n ε μ (f x)) Q := by
  apply (integrable_const (4:ℝ)).mono' ((splitLoss_meas n ε μ).comp mf).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ splitLoss n ε μ (f x) from sq_nonneg _)]
  exact splitLoss_le hμ _ _

def sliceMSE (n : ℕ) (ε μ : ℝ) (h : ℝ → ℝ) (y : Fin n → ℝ) :=
  ∫ g, splitLoss n ε μ (y,g) ∂eightLaw ε h

theorem sliceMSE_le (hp : PilotBand n ε) (hh : BandShape h)
    (hμ : μ ∈ Icc (-1:ℝ) 1) (y : Fin n → ℝ) :
    sliceMSE n ε μ h y ≤ capSquare ε*capConditional ε h (pilotZ n ε y) ∧
    sliceMSE n ε μ h y ≤ 4 := by
  let _ := hh.prob hp.unit
  have hi : Integrable (fun g => splitLoss n ε μ (y,g)) (eightLaw ε h) :=
    splitLoss_int (f := fun g => (y,g)) (measurable_const.prodMk measurable_id) hμ ε
  constructor
  · rw [← cap_conditional hh hp.small hp.pos,← integral_const_mul]
    exact integral_mono hi ((eightError_lp hh hp.small _).integrable_sq.const_mul _)
      (fun g => splitLoss_unclipped hμ ε (y,g))
  · have hv := integral_mono hi (integrable_const (4:ℝ)) (fun g => splitLoss_le hμ ε (y,g))
    simpa only [integral_const,probReal_univ,one_smul,sliceMSE] using hv

theorem splitLoss_upper (hp : PilotBand n ε) (hh : BandShape h) (hμ : μ ∈ Icc (-1:ℝ) 1) :
    (∫ p, splitLoss n ε μ p ∂splitLaw n ε h) ≤ capU (n+48) ε := by
  let _ := hh.prob hp.unit
  have hi : Integrable (splitLoss n ε μ) (splitLaw n ε h) :=
    splitLoss_int (f := id) measurable_id hμ ε
  have hj : Integrable (sliceMSE n ε μ h) (pilotLaw n ε h) := hi.integral_prod_left
  have he : (∫ p, splitLoss n ε μ p ∂splitLaw n ε h) =
      ∫ y, sliceMSE n ε μ h y ∂pilotLaw n ε h := integral_prod _ hi
  rw [he,← integral_add_compl (pilotGood_meas n ε h) hj]
  apply le_trans _ (goodRisk_bound hp hh)
  apply add_le_add
  · rw [goodRisk,← integral_const_mul]
    exact integral_mono hj.restrict ((conditional_integrable hp hh).const_mul _)
      (fun y => (sliceMSE_le hp hh hμ y).1)
  · have hv := integral_mono (hj.restrict (s := (pilotGood n ε h)ᶜ)) (integrable_const (4:ℝ))
      (fun y => (sliceMSE_le hp hh hμ y).2)
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at hv

end
end V8.RealModel
