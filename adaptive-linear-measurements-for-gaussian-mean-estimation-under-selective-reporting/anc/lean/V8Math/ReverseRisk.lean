import V8Math.HarmonicBayes
import V8Math.EdgePair

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {Ω : Type} [MeasurableSpace Ω] {G P Q : Measure Ω} {f g : Ω → ℝ}

variable [IsProbabilityMeasure G] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {η : ℝ}

theorem reverse_KL_risk (hη : 0 ≤ η) (ha : P ≪ G) (hb : Q ≪ G)
    (hp : klDiv G P ≤ ENNReal.ofReal η) (hq : klDiv G Q ≤ ENNReal.ofReal η)
    {d : Ω → ℝ} (md : Measurable d) (bd : UniformBound d) (u : ℝ) :
    u^2*(1-2*η) ≤ ((∫ x, (d x-u)^2 ∂P)+(∫ x, (d x- -u)^2 ∂Q))/2 := by
  obtain ⟨hf,he⟩ := positiveDensity_of_reverse ha (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp)
  obtain ⟨hg,hk⟩ := positiveDensity_of_reverse hb (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq)
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
  rw [ENNReal.toReal_ofReal hη] at h₁ h₂
  have hz := harmonic_mass_lower hf hg
  have ht := posterior_excess hf hg md bd u
  rw [he,hk] at hz ht
  rw [ht]
  apply le_add_of_le_of_nonneg
  · exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  · exact integral_nonneg (fun x => mul_nonneg (arithmeticDensity_pos hf hg x).le (sq_nonneg _))

variable {S : Type} [MeasurableSpace S] {N n l : ℕ} {d : LinearPolicy (Fin N) n S}
    {A B R : Measure ℝ} {θ u ε : ℝ} {M : Measure S} [IsProbabilityMeasure M]

theorem HardPair.risk (h : HardPair d M R A B θ u ε η) (hη : 0 ≤ η)
    {D : S × (Fin n → ℝ) → ℝ} (md : Measurable D) (bd : UniformBound D) :
    u^2*(1-2*η) ≤ ((∫ x, (D x-(θ+u))^2 ∂d.iidLaw M A) +
      (∫ x, (D x-(θ-u))^2 ∂d.iidLaw M B))/2 := by
  let _ := h.prob
  let _ := h.plus.1
  let _ := h.minus.1
  let _ := d.iidLaw_prob M R
  let _ := d.iidLaw_prob M A
  let _ := d.iidLaw_prob M B
  have hmm : Measurable (fun x => D x-θ) := md.sub_const _
  have hh := reverse_KL_risk hη h.acPlus h.acMinus h.klPlus h.klMinus
    hmm (bd.sub (UniformBound.const θ)) u
  simp_rw [show ∀ x, D x-θ-u = D x-(θ+u) by intro x;ring,
    show ∀ x, D x-θ- -u = D x-(θ-u) by intro x;ring] at hh
  exact hh

end
end V8.RealModel
