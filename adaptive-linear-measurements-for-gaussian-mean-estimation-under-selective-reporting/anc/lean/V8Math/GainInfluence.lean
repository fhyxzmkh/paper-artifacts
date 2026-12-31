import V8Math.GainGate
import V8Math.MarginalLikelihood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainF (z : ℝ) := 2*marginalL gainBase z+(1-capBiasUnit)*rawSignScore z

theorem gainF_meas : Measurable gainF :=
  ((gainBase_meas.stronglyMeasurable.integral_prod_right' (ν := standardG)).measurable.const_mul 2).add (rawSignScore_meas.const_mul _)

theorem gainF_lp : MemLp gainF 2 standardG :=
  ((marginalL_lp gainBase_lp).const_mul 2).add (rawSignScore_lp.const_mul _)

theorem gainF_formula (z : ℝ) :
    gainF z = (3-capBiasUnit)*rawSignScore z+2*∫ y, gainCorr (z,y) ∂standardG := by
  have hi : Integrable (fun y => gainCorr (z,y)) standardG :=
    (gainCorr_bound.comp (fun y => (z,y))).integrable
      (gainCorr_meas.comp (measurable_const.prodMk measurable_id'))
  have hj : Integrable (fun y => rawSignScore z+rawSignScore y) standardG :=
    (integrable_const _).add raw_score_fourLp.integrable
  unfold gainF marginalL gainBase gainPair
  rw [integral_add hj hi,integral_add (integrable_const _) raw_score_fourLp.integrable,
    integral_const,probReal_univ,one_smul,rawSignScore_mean]
  ring

theorem gainCorr_neg (x y : ℝ) : gainCorr (-x,-y) = -gainCorr (x,y) := by
  have hu : gainU (-x,-y) = -gainU (x,y) := by unfold gainU;ring
  have hs (v : ℝ) : splitGain (-v) = splitGain v := by simp [splitGain,oddGaussianTail_odd]
  simp only [gainCorr,gainGate,hu,hs,oddGaussianTail_odd,signStep_odd]
  ring

theorem gainF_odd (z : ℝ) : gainF (-z) = -gainF z := by
  have hm : Measurable (fun y => gainCorr (-z,y)) :=
    gainCorr_meas.comp (measurable_const.prodMk measurable_id')
  rw [gainF_formula,gainF_formula,raw_score_odd,preserved_integral standardG_neg_preserve hm]
  simp_rw [show ∀ y, (MeasurableEquiv.neg ℝ) y = -y from fun _ => rfl,gainCorr_neg,integral_neg]
  ring

def pairTest (f : ℝ → ℝ) (p : ℝ × ℝ) := f p.1+f p.2
def groupTest (f : ℝ → ℝ) (p : Group3) := f p.1+f p.2.1+f p.2.2

variable {f : ℝ → ℝ}

theorem pairTest_lp (hf : MemLp f 2 standardG) : MemLp (pairTest f) 2 planeG :=
  (hf.comp_measurePreserving measurePreserving_fst).add (hf.comp_measurePreserving measurePreserving_snd)

theorem groupTest_lp (hf : MemLp f 2 standardG) : MemLp (groupTest f) 2 groupG :=
  ((pairTest_lp hf).comp_measurePreserving groupLeft_preserving).add
    (hf.comp_measurePreserving groupRight_preserving)

theorem gainBase_test (mf : Measurable f) (hf : MemLp f 2 standardG) :
    (∫ p, gainBase p*pairTest f p ∂planeG) = 2*∫ x, marginalL gainBase x*f x ∂standardG := by
  have h₁ : Integrable (fun p => gainBase p*f p.1) planeG :=
    gainBase_lp.integrable_mul (hf.comp_measurePreserving measurePreserving_fst)
  have h₂ : Integrable (fun p => gainBase p*f p.2) planeG :=
    gainBase_lp.integrable_mul (hf.comp_measurePreserving measurePreserving_snd)
  have hm : Measurable (fun p => gainBase p*f p.2) :=
    gainBase_meas.mul (mf.comp measurable_snd)
  unfold pairTest
  simp_rw [mul_add]
  rw [integral_add h₁ h₂,preserved_integral (Measure.measurePreserving_swap
    (μ := standardG) (ν := standardG)) hm]
  simp only [gainBase_swap,Prod.snd_swap]
  rw [← two_mul,integral_prod _ h₁]
  simp_rw [integral_mul_const,marginalL]

end
end V8.RealModel
