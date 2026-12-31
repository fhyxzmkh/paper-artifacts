import V8Math.ActualGain

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
  {Q : Measure α} {P : Measure Ω}

/-- A pointwise nonnegative representative, specified by equality of measures. -/
def ProjectedDensity (T : α → Ω) (Q : Measure α) (P : Measure Ω) (L : Ω → ℝ) : Prop :=
  Measurable L ∧ (∀ z, 0 ≤ L z) ∧
  Q.map T = P.withDensity (fun z => ENNReal.ofReal (L z))

theorem density_change_variables {T : α → Ω} {L : Ω → ℝ} (ht : Measurable T)
    (h : ProjectedDensity T Q P L) {g : Ω → ℝ} (hm : Measurable g) (hi : Integrable (g ∘ T) Q) :
    Integrable (fun z => g z * L z) P ∧
    (∫ r, (g ∘ T) r ∂Q) = ∫ z, g z * L z ∂P := by
  obtain ⟨ml,hl,eq⟩ := h
  have hf : ∀ᵐ z ∂P, ENNReal.ofReal (L z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he (z : Ω) : (ENNReal.ofReal (L z)).toReal = L z := ENNReal.toReal_ofReal (hl z)
  have hj := (integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable).mpr hi
  rw [eq,integrable_withDensity_iff ml.ennreal_ofReal hf] at hj
  simp_rw [he] at hj
  refine ⟨hj,?_⟩
  simp only [Function.comp_apply]
  rw [← integral_map ht.aemeasurable hm.aestronglyMeasurable,eq,
    integral_withDensity_eq_integral_toReal_smul ml.ennreal_ofReal hf]
  simp_rw [he,smul_eq_mul,mul_comm (L _) _]

def signedHalf (L₁ L₂ : Ω → ℝ) (z : Ω) := (L₁ z - L₂ z)/2
def commonHalf (L₁ L₂ : Ω → ℝ) (z : Ω) := (L₁ z + L₂ z)/2

omit [MeasurableSpace Ω] in
theorem half_domination {L₁ L₂ : Ω → ℝ} (h₁ : ∀ z, 0 ≤ L₁ z) (h₂ : ∀ z, 0 ≤ L₂ z)
    (z : Ω) : |signedHalf L₁ L₂ z| ≤ commonHalf L₁ L₂ z := by
  unfold signedHalf commonHalf
  exact abs_le.mpr ⟨by linarith [h₁ z],by linarith [h₂ z]⟩

theorem half_memLp {L₁ L₂ : Ω → ℝ} (h₁ : MemLp L₁ 2 P) (h₂ : MemLp L₂ 2 P) :
    MemLp (commonHalf L₁ L₂) 2 P ∧ MemLp (signedHalf L₁ L₂) 2 P := by
  unfold commonHalf signedHalf
  simp only [div_eq_mul_inv]
  exact ⟨(h₁.add h₂).mul_const _,(h₁.sub h₂).mul_const _⟩

end
end V8.RealModel
