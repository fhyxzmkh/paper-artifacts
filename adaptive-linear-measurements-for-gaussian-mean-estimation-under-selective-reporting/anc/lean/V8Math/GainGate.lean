import V8Math.GainOrthogonal

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainU (p : ℝ × ℝ) := (p.1+p.2)/√2
def gainGate (p : ℝ × ℝ) := if signVariance < splitGain (gainU p) then (0:ℝ) else 1
def gainCorr (p : ℝ × ℝ) :=
  gainGate p * (signStep p.1+signStep p.2-2*oddGaussianTail (gainU p))
def gainBase (p : ℝ × ℝ) := gainPair p+gainCorr p

theorem gainU_preserves : MeasurePreserving gainU planeG standardG := by
  have h := (measurePreserving_fst (ν := standardG)).comp
    (planeRotate_preserving halfNoise_rotation)
  have he : gainU = Prod.fst ∘ planeRotate halfNoise halfNoise := by
    ext p
    simp only [gainU,Function.comp_apply,planeRotate,halfNoise_eq_div]
    ring
  rw [he];exact h

theorem gainGate_meas : Measurable gainGate :=
  Measurable.ite (gainU_preserves.measurable gainChoice_meas) measurable_const measurable_const

theorem gainGate_bound : UniformBound gainGate := by
  refine ⟨1,zero_le_one,?_⟩
  intro p
  unfold gainGate
  split <;> norm_num

theorem gainGate_mean : (∫ p, gainGate p ∂planeG) = 1-capBiasUnit := by
  have he : gainGate = fun p => 1 - gainChoice.indicator (fun _ => (1:ℝ)) (gainU p) := by
    ext p
    by_cases hp : signVariance < splitGain (gainU p)
    · rw [indicator_of_mem (show gainU p ∈ gainChoice from hp),gainGate,ite_eq_left hp,sub_self]
    · rw [indicator_of_notMem (show gainU p ∉ gainChoice from hp),gainGate,ite_eq_right hp,sub_zero]
  have hm : Measurable (gainChoice.indicator (fun _ => (1:ℝ))) :=
    measurable_const.indicator gainChoice_meas
  have hi := gainU_preserves.integrable_comp_of_integrable
    ((integrable_const (1:ℝ)).indicator gainChoice_meas)
  simp only [Function.comp_def] at hi
  rw [he,integral_sub (integrable_const _) hi,← preserved_integral gainU_preserves hm,
    integral_const,probReal_univ,one_smul,integral_indicator_const _ gainChoice_meas,
    smul_eq_mul,mul_one,gainChoice_prob]

theorem gainCorr_meas : Measurable gainCorr :=
  gainGate_meas.mul (((signStep_meas.comp measurable_fst).add
    (signStep_meas.comp measurable_snd)).sub
      ((oddGaussianTail_meas.comp gainU_preserves.measurable).const_mul _))

theorem gainCorr_bound : UniformBound gainCorr :=
  gainGate_bound.mul (((sign_shape.uniform.comp Prod.fst).add
    (sign_shape.uniform.comp Prod.snd)).sub
      ((UniformBound.const 2).mul ((show UniformBound oddGaussianTail from
        ⟨1,zero_le_one,oddGaussianTail_bound⟩).comp gainU)))

theorem gainBase_lp : MemLp gainBase 2 planeG :=
  gainPair_four.second.add (FourthLp.of_bound gainCorr_bound gainCorr_meas).second

theorem gainBase_meas : Measurable gainBase := gainPair_meas.add gainCorr_meas

theorem gainBase_swap (p : ℝ × ℝ) : gainBase p.swap = gainBase p := by
  have hu : gainU p.swap = gainU p := by simp [gainU,add_comm]
  simp only [gainBase,gainPair,gainCorr,gainGate,hu,Prod.fst_swap,Prod.snd_swap,
    add_comm (signStep p.2) (signStep p.1),
    add_comm (rawSignScore p.2) (rawSignScore p.1)]

theorem gainT_decomp (p : Group3) : gainT p =
    gainBase (p.1,p.2.1)+gainGate (p.1,p.2.1)*rawSignScore p.2.2 := by
  have hu : gainU (p.1,p.2.1) = groupU p := rfl
  simp only [gainT,gainBase,gainPair,gainCorr,gainGate,hu]
  split
  · ring
  · unfold gainMean rawSignScore groupU
    field_simp
    ring

end
end V8.RealModel
