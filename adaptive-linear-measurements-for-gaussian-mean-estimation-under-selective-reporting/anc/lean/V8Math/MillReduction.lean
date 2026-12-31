import V8Math.MillPlain

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {P Q : Measure ℝ} {u η τ ε L : ℝ} {N m : ℕ}

theorem center_all_rows (hp : InBand u ε P) (hq : InBand (-u) ε Q)
    (h : ∀ k ≤ m, ∀ B : Fin k → Option (Fin N) → ℝ, OrthoRows B → CenterSpace τ B →
      ∀ ψ : (Fin k → ℝ) → ℝ, Measurable ψ → (∀ z, ψ z ∈ Icc (-1:ℝ) 1) →
      L ≤ (centerRisk B τ u ψ P+centerRisk B τ (-u) ψ Q)/2) :
    L-centerTailCost u τ ≤ fixedMinimax N m ε := by
  apply center_minimax_reduce hp hq
  intro A δ mδ bδ
  obtain ⟨k,hk,B,ho,hs⟩ := exists_ortho_rows (centerRows τ A)
  obtain ⟨ψ,hψ,bψ,hδ⟩ := fixedOutput_transfer hs mδ bδ
  rw [Fintype.card_fin] at hk
  rw [← centerRisk_transfer hδ P,← centerRisk_transfer hδ Q]
  exact h k hk B ho (CenterSpace.of_span hs) ψ hψ bψ

theorem mill_plain_minimax (hp : InBand u ε P) (hq : InBand (-u) ε Q)
    (hu : 0 < u) (ht : 0 < τ) (he : 0 ≤ η) (h₁ : CenterAlt P u η) (h₂ : CenterAlt Q u η)
    (hc : 0 ≤ 1-u^2-2*(m*η)) (N : ℕ) :
    u^2*(1-2*(m*η))+(1-u^2-2*(m*η))/(N+1/τ^2)-centerTailCost u τ ≤
      fixedMinimax N m ε := by
  let _ := hp.1
  let _ := hq.1
  apply center_all_rows hp hq
  intro k hk B ho hs ψ mψ bψ
  have hm : Fintype.card (Fin k) ≤ m := by rwa [Fintype.card_fin]
  simpa only [Fintype.card_fin] using mill_plain_bound ho hs hm hu ht he h₁ h₂ hc mψ bψ

end
end V8.RealModel
