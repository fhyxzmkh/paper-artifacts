import SlabLoss
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
noncomputable section
namespace NNM
variable {Ω : Type} [MeasurableSpace Ω]

lemma pair_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (l r : Ω → ℝ)
    (hl : Integrable l μ) (hr : Integrable r μ) (b : ℝ)
    (h : ∀ ω, 2*b ≤ l ω + r ω) :
    b ≤ max (∫ ω, l ω ∂μ) (∫ ω, r ω ∂μ) := by
  have e := integral_mono (integrable_const (2*b)) (hl.add hr) h
  simp only [Pi.add_apply] at e
  rw [integral_add hl hr] at e
  simp only [integral_const,probReal_univ,one_smul] at e
  linarith [le_max_left (∫ ω, l ω ∂μ) (∫ ω, r ω ∂μ),
    le_max_right (∫ ω, l ω ∂μ) (∫ ω, r ω ∂μ)]

theorem slab_law (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ℕ) (a u : ℝ)
    (ha : 0 ≤ a) (Z : Ω → Panel P) (k : ℕ) (hk : k=1 ∨ k=2)
    (hl : Integrable (fun ω => nuclear (Z ω - slab P a u)^k) μ)
    (hr : Integrable (fun ω => nuclear (Z ω - slab P (-a) u)^k) μ) :
    (P*a)^k ≤ max (∫ ω, nuclear (Z ω - slab P a u)^k ∂μ)
      (∫ ω, nuclear (Z ω - slab P (-a) u)^k ∂μ) := by
  apply pair_integral μ _ _ hl hr
  intro ω
  rcases hk with rfl|rfl
  · simpa using (slab_losses P a u ha (Z ω)).1
  · exact (slab_losses P a u ha (Z ω)).2
end NNM
