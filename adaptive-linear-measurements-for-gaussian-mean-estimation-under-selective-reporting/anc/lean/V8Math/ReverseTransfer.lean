import V8Math.HarmonicOverlap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {Ω : Type} [MeasurableSpace Ω] {G P Q : Measure Ω} {f g : Ω → ℝ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c b η : ℝ}

theorem CommonMass.expectation_le (h : CommonMass P Q c) (hb : 0 ≤ b)
    (mf : Measurable f) (hf : ∀ x, f x ∈ Icc (0:ℝ) b) :
    (∫ x, f x ∂P) ≤ (∫ x, f x ∂Q) + b*(1-c) := by
  obtain ⟨M,hm,hn,hc⟩ := h
  let _ := isFiniteMeasure_of_le P hm
  have bd : UniformBound f := ⟨b,hb,fun x => by rw [abs_of_nonneg (hf x).1];exact (hf x).2⟩
  have hp := bd.integrable (μ := P) mf
  have hi := bd.integrable (μ := Q) mf
  have hh := integral_mono_measure hm (ae_of_all _ fun x => sub_nonneg.mpr (hf x).2)
    ((integrable_const b).sub hp)
  have hk := integral_mono_measure hn (ae_of_all _ fun x => (hf x).1) hi
  rw [integral_sub (integrable_const _) hp,integral_sub (integrable_const _) (hp.mono_measure hm),
    integral_const,integral_const,show P.real univ = 1 from probReal_univ,one_smul,smul_eq_mul] at hh
  linarith [mul_le_mul_of_nonneg_right hc hb]

theorem reverse_transfer (ha : Q ≪ P) (he : 0 ≤ η) (hk : klDiv P Q ≤ ENNReal.ofReal η)
    (hb : 0 ≤ b) (mf : Measurable f) (hf : ∀ x, f x ∈ Icc (0:ℝ) b) :
    (∫ x, f x ∂P) ≤ (∫ x, f x ∂Q) + b*√η := by
  have h := reverse_overlap (Measure.AbsolutelyContinuous.refl P) ha
    (by rw [klDiv_self];exact ENNReal.zero_ne_top) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)
  rw [klDiv_self,ENNReal.toReal_zero,zero_add] at h
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal he] at hh
  have hu := (h.relax (sub_le_sub (le_refl 1) (sqrt_le_sqrt hh))).expectation_le hb mf hf
  rwa [sub_sub_cancel] at hu

end
end V8.RealModel
