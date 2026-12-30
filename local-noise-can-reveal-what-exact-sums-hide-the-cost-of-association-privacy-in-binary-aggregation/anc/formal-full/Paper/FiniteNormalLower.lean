import Paper.CountJitterModel
import Paper.LatticeNormalRisk
import Paper.NormalMinimaxBounded

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory

noncomputable def extendCountDecision {n : ℕ} (f : Fin (n+1) → ℝ) (k : ℤ) : ℝ :=
  if h : k.toNat < n+1 then f ⟨k.toNat,h⟩ else 0

@[simp] theorem extendCountDecision_apply_count {n : ℕ} (f : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    extendCountDecision f (k.val : ℤ) = f k := by
  unfold extendCountDecision
  simp [k.isLt]

theorem extendCountDecision_mem {n : ℕ} (f : Fin (n+1) → ℝ)
    (hf : ∀ k, f k ∈ Set.Icc (-1 : ℝ) 1) (k : ℤ) :
    extendCountDecision f k ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold extendCountDecision
  split
  · exact hf _
  · constructor <;> norm_num

theorem normalMinimax_lower_of_population_count_rule {n : ℕ} (hn : 0 < n) (m A τ : ℝ)
    (f : Fin (n+1) → ℝ) (hf : ∀ k, f k ∈ Set.Icc (-1 : ℝ) 1)
    (hτ : ∀ θ ∈ Set.Icc (-1 : ℝ) 1, signCountNormalL1 n (fun _ => m*θ) ≤ τ)
    (hLoss : ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      ∑ k, Score.observedMass n m θ k * (f k-θ)^2 ≤ A) :
    normalMinimax (Real.sqrt n*m) ≤ A+4*τ := by
  let a := signUncenteredOrigin n
  let d := signLatticeSpacing n
  let h (z : ℝ) := extendCountDecision f (latticeRound a d z)
  apply normalMinimax_le_of_boundedRule (Real.sqrt n*m) (A+4*τ) h
    ((measurable_of_countable (extendCountDecision f)).comp (measurable_latticeRound a d))
    (fun z => extendCountDecision_mem f hf (latticeRound a d z))
  intro θ
  have hApprox := hτ θ.val θ.property
  rw [signCountNormalL1, signCountJitterDensity_population_count,
    signNormalizedCenter_random_input hn] at hApprox
  have hRound := gaussian_round_loss_le_lattice_loss (Score.observedMass n m θ.val)
    (fun k => (k.val : ℤ)) a d (signLatticeSpacing_pos hn) (Real.sqrt n*m*θ.val)
    (extendCountDecision f) (extendCountDecision_mem f hf)
    θ.property hApprox
  simp only [extendCountDecision_apply_count] at hRound
  exact hRound.trans (add_le_add (hLoss θ.val θ.property) le_rfl)

end Paper
