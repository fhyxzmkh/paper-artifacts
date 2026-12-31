import V8Math.SampleMoments
import V8Math.RotationRead

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def signInput (ι : Type) [Fintype ι] (t : ℝ) := (signSample ι t).prod standardG

theorem signInput_prob (ι : Type) [Fintype ι] {t : ℝ} (ht : |t| ≤ 1) :
    IsProbabilityMeasure (signInput ι t) := by
  let _ := signSample_prob ι ht
  unfold signInput
  infer_instance

theorem shiftSignal_lp (b : κ → ι → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    MemLp (rowRead (shiftVector b)) 2 (signSample ι t) := by
  let _ := (signSignal_inBand ht le_rfl).1
  exact rowRead_lp (signSignal_lp ht) _

theorem shiftSignal_mean (b : κ → ι → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    (∫ x, rowRead (shiftVector b) x ∂signSample ι t) = 0 := by
  let _ := (signSignal_inBand ht le_rfl).1
  rw [signSample,rowRead_expectation (signSignal_lp ht),
    signSignal_mean ht,mul_zero]

theorem shiftSignal_second {b : κ → ι → ℝ} (ho : OrthoRows b) {t : ℝ} (ht : |t| ≤ 1) :
    (∫ x, (rowRead (shiftVector b) x)^2 ∂signSample ι t) =
      shiftPower b * (1-(t*capBiasUnit)^2) := by
  let _ := (signSignal_inBand ht le_rfl).1
  rw [signSample,rowRead_second (signSignal_lp ht) (signSignal_mean ht),
    shiftVector_norm ho,signSignal_second ht]

def auxCoordinate (b : κ → ι → ℝ) (r : (ι → ℝ) × ℝ) := hValue b r.1 r.2

theorem auxCoordinate_lp (b : κ → ι → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    MemLp (auxCoordinate b) 2 (signInput ι t) := by
  let _ := signSample_prob ι ht
  have h : MemLp (fun r => r.2) 2 (signInput ι t) :=
    standardG_memLp.comp_measurePreserving (measurePreserving_snd (μ := signSample ι t))
  have hj : MemLp (fun r => rowRead (shiftVector b) r.1) 2 (signInput ι t) :=
    (shiftSignal_lp b ht).comp_measurePreserving (measurePreserving_fst (ν := standardG))
  unfold auxCoordinate
  simp_rw [hValue_eq]
  exact (h.sub hj).const_mul _

theorem auxCoordinate_mean (b : κ → ι → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    (∫ r, auxCoordinate b r ∂signInput ι t) = 0 := by
  let _ := signSample_prob ι ht
  have hg := (standardG_memLp.integrable (by norm_num)).comp_snd (signSample ι t)
  have hw := ((shiftSignal_lp b ht).integrable (by norm_num)).comp_fst standardG
  unfold auxCoordinate signInput
  simp_rw [hValue_eq]
  rw [integral_const_mul,integral_sub hg hw,integral_fun_snd (fun g : ℝ => g),
    integral_fun_fst (rowRead (shiftVector b)),integral_id_gaussianReal,shiftSignal_mean b ht]
  simp

theorem auxCoordinate_second {b : κ → ι → ℝ} (ho : OrthoRows b) {t : ℝ} (ht : |t| ≤ 1) :
    (∫ r, (auxCoordinate b r)^2 ∂signInput ι t) =
      1 - (1-atten b^2)*(t*capBiasUnit)^2 := by
  let _ := signSample_prob ι ht
  let f := rowRead (shiftVector b)
  have hg : MemLp (fun r => r.2) 2 ((signSample ι t).prod standardG) :=
    standardG_memLp.comp_measurePreserving measurePreserving_snd
  have hw : MemLp (fun r => f r.1) 2 ((signSample ι t).prod standardG) :=
    (shiftSignal_lp b ht).comp_measurePreserving measurePreserving_fst
  have hc : Integrable (fun r => 2 * (f r.1 * r.2)) ((signSample ι t).prod standardG) :=
    (hw.integrable_mul hg).const_mul 2
  have e (r : (ι → ℝ) × ℝ) : (auxCoordinate b r)^2 =
      atten b^2 * (r.2^2 + (f r.1)^2 - 2*(f r.1*r.2)) := by
    rw [auxCoordinate,hValue_eq]
    unfold f
    ring
  have hi : Integrable (fun r => r.2^2 + (f r.1)^2) ((signSample ι t).prod standardG) :=
    hg.integrable_sq.add hw.integrable_sq
  unfold signInput
  simp_rw [e]
  rw [integral_const_mul,integral_sub hi hc,integral_add hg.integrable_sq hw.integrable_sq,
    integral_const_mul,integral_prod_mul f (fun g : ℝ => g),integral_id_gaussianReal,
    integral_fun_snd (fun g : ℝ => g^2),integral_fun_fst (fun x => f x ^ 2),
    standardG_second,probReal_univ,probReal_univ,one_smul,one_smul]
  unfold f
  rw [shiftSignal_second ho ht]
  linear_combination (1-(t*capBiasUnit)^2) * atten_eq b

end
end V8.RealModel
