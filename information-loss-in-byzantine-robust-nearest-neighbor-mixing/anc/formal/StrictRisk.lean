import StrictIso
import SlabLaw
open MeasureTheory
noncomputable section
namespace NNM
variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]

lemma nuc_flip (X Y : Sq I) : nuclear (X-Y) ≤ nuclear (Y-X) := by
  obtain ⟨A,h,e⟩ := (best_exists (X-Y)).choose_spec.2.1
  have m : -A ∈ ballSq I := fun v => by simpa [Matrix.neg_mulVec] using h v
  have k := nuclear_gain (Y-X) _ m
  rw [gain_flip,gain_diff] at k
  change gain _ _ = nuclear (X-Y) at e
  rw [gain_diff] at e
  linarith

theorem spin_risk (μ : Measure Ω) [IsProbabilityMeasure μ] (M N : Sq I)
    (Z : Ω → Sq I) (P f h β : ℝ) (p : 0 < P) (pf : 0 < f) (ph : 0 < h)
    (sep : nuclear (M-N) = 2*(f*β/h)*Real.sqrt P)
    (ok : ∀ k : ℕ, (k=1 ∨ k=2) →
      Integrable (fun ω => nuclear (Z ω-M)^k) μ ∧ Integrable (fun ω => nuclear (Z ω-N)^k) μ) :
    let worst (k : ℕ) := max (∫ ω, nuclear (Z ω-M)^k ∂μ) (∫ ω, nuclear (Z ω-N)^k ∂μ)
    β*Real.sqrt P/5 * (5*f/h) ≤ worst 1 ∧
    β^2*(f/h)*P/9 * (9*f/h) ≤ worst 2 := by
  intro worst
  have u (ω : Ω) : 2*(f*β/h)*Real.sqrt P ≤ nuclear (Z ω-M)+nuclear (Z ω-N) := by
    rw [←sep]
    exact (nuc_triangle M N (Z ω)).trans (add_le_add (nuc_flip _ _) (nuc_flip _ _))
  constructor
  · obtain ⟨l,r⟩ := ok 1 (.inl rfl)
    apply pair_integral μ _ _ l r
    intro ω
    simp only [pow_one]
    convert u ω using 1
    ring
  obtain ⟨l,r⟩ := ok 2 (.inr rfl)
  apply pair_integral μ _ _ l r
  intro ω
  have t := u ω
  have n := nuclear_nn (M-N)
  rw [sep] at n
  have q := pow_le_pow_left₀ n t 2
  rw [mul_pow,Real.sq_sqrt p.le] at q
  have e : 2*(β^2*(f/h)*P/9*(9*f/h)) = (2*(f*β/h))^2*P/2 := by ring
  rw [e]
  nlinarith only [q,sq_nonneg (nuclear (Z ω-M)-nuclear (Z ω-N))]
end NNM
