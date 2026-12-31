import V8Math.MedianLayer

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def eventLow (a : ℝ) := max (a/2) (1.5*a-0.5)
def eventHigh (a : ℝ) := min (1.5*a) (0.5*a+0.5)

theorem event_low_eq (a : ℝ) : eventLow a = a - 1/2 * min a (1-a) := by
  simp only [eventLow,max_def,min_def]
  split_ifs <;> linarith

theorem event_high_eq (a : ℝ) : eventHigh a = a + 1/2 * min a (1-a) := by
  simp only [eventHigh,min_def]
  split_ifs <;> linarith

namespace Encoder

def meanBit (f : Encoder) (μ : ℝ) := ∫ x, f.f x ∂gaussianReal μ 1
def spread (f : Encoder) (μ : ℝ) := deviation (gaussianReal μ 1) f.f
def lower (f : Encoder) (μ : ℝ) := f.meanBit μ - 1/2*f.spread μ
def upper (f : Encoder) (μ : ℝ) := f.meanBit μ + 1/2*f.spread μ

theorem half_interval (f : Encoder) (μ : ℝ) :
    bitRange μ (1/2) f.f = Icc (f.lower μ) (f.upper μ) :=
  bit_range μ ⟨by norm_num,le_rfl⟩ f.meas f.valid

theorem mean_mem (f : Encoder) (μ : ℝ) : f.meanBit μ ∈ Icc (f.lower μ) (f.upper μ) := by
  rw [← f.half_interval]
  exact ⟨_,gaussian_in_band μ (by norm_num),rfl⟩

theorem interval_valid (f : Encoder) (μ : ℝ) :
    Icc (f.lower μ) (f.upper μ) ⊆ Icc (0:ℝ) 1 := by
  rw [← f.half_interval]
  rintro z ⟨P,hp,rfl⟩
  let _ := hp.1
  exact f.mean_range P

theorem ordered (f : Encoder) (μ : ℝ) : f.lower μ ≤ f.upper μ :=
  (f.mean_mem μ).1.trans (f.mean_mem μ).2

theorem lower_mem (f : Encoder) (μ : ℝ) : f.lower μ ∈ bitRange μ (1/2) f.f := by
  rw [f.half_interval]
  exact left_mem_Icc.mpr (f.ordered μ)

theorem upper_mem (f : Encoder) (μ : ℝ) : f.upper μ ∈ bitRange μ (1/2) f.f := by
  rw [f.half_interval]
  exact right_mem_Icc.mpr (f.ordered μ)

theorem lower_layer (f : Encoder) (μ : ℝ) :
    Integrable (fun z => eventLow (f.chance (gaussianReal μ 1) z)) uniformCoin ∧
    (∫ z, eventLow (f.chance (gaussianReal μ 1) z) ∂uniformCoin) = f.lower μ := by
  obtain ⟨hi,he⟩ := f.chance_integral (gaussianReal μ 1)
  obtain ⟨hj,hf⟩ := f.deviation_layer (gaussianReal μ 1)
  simp_rw [event_low_eq]
  refine ⟨hi.sub (hj.const_mul _),?_⟩
  rw [integral_sub hi (hj.const_mul _),integral_const_mul,he,hf]
  rfl

theorem upper_layer (f : Encoder) (μ : ℝ) :
    Integrable (fun z => eventHigh (f.chance (gaussianReal μ 1) z)) uniformCoin ∧
    (∫ z, eventHigh (f.chance (gaussianReal μ 1) z) ∂uniformCoin) = f.upper μ := by
  obtain ⟨hi,he⟩ := f.chance_integral (gaussianReal μ 1)
  obtain ⟨hj,hf⟩ := f.deviation_layer (gaussianReal μ 1)
  simp_rw [event_high_eq]
  refine ⟨hi.add (hj.const_mul _),?_⟩
  rw [integral_add hi (hj.const_mul _),integral_const_mul,he,hf]
  rfl

theorem layers_support (f : Encoder) (x₁ x₂ x₃ x₄ l a c : ℝ)
    (h : ∀ E : Set ℝ, MeasurableSet E →
      eventLow ((gaussianReal x₂ 1).real E)/l - eventHigh ((gaussianReal x₁ 1).real E) +
      a*(eventLow ((gaussianReal x₄ 1).real E)-eventHigh ((gaussianReal x₃ 1).real E)) ≤ c) :
    f.lower x₂/l - f.upper x₁ + a*(f.lower x₄-f.upper x₃) ≤ c := by
  obtain ⟨i₁,e₁⟩ := f.upper_layer x₁
  obtain ⟨i₂,e₂⟩ := f.lower_layer x₂
  obtain ⟨i₃,e₃⟩ := f.upper_layer x₃
  obtain ⟨i₄,e₄⟩ := f.lower_layer x₄
  rw [← e₁,← e₂,← e₃,← e₄,← integral_div,← integral_sub (i₂.div_const _) i₁,
    ← integral_sub i₄ i₃,← integral_const_mul]
  have hi := ((i₂.div_const l).sub i₁).add ((i₄.sub i₃).const_mul a)
  have hh := integral_mono hi (integrable_const c) (fun z => h _ (f.level_meas z))
  rw [integral_const,probReal_univ,one_smul] at hh
  rw [← integral_add (f := fun z => eventLow (f.chance (gaussianReal x₂ 1) z)/l -
    eventHigh (f.chance (gaussianReal x₁ 1) z)) (g := fun z => a *
    (eventLow (f.chance (gaussianReal x₄ 1) z)-eventHigh (f.chance (gaussianReal x₃ 1) z)))
    ((i₂.div_const l).sub i₁) ((i₄.sub i₃).const_mul a)]
  exact hh

end Encoder

end
end V8.RealModel
