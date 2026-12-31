import V8Math.CenterAverage

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {P Q : Measure ℝ} {N m : ℕ} {τ u η ε : ℝ}

theorem center_minimax_reduce (hp : InBand u ε P) (hq : InBand (-u) ε Q)
    {L : ℝ} (h : ∀ (A : Fin m → Fin N → ℝ) (δ : (Fin m → ℝ) → ℝ),
      Measurable δ → (∀ z, δ z ∈ Icc (-1:ℝ) 1) →
      L ≤ (latentRisk P τ u (fixedOutput A δ)+latentRisk Q τ (-u) (fixedOutput A δ))/2) :
    L-centerTailCost u τ ≤ fixedMinimax N m ε := by
  let _ := hp.1
  let _ := hq.1
  refine le_csInf (planRisks_nonempty (show noConstraint (I := Fin N) (K := Fin m) 0 from trivial)
    _ _) ?_
  rintro _ ⟨seed,d,hd,rfl⟩
  obtain ⟨hi,hl⟩ := center_seed_average seed d hp τ
  obtain ⟨hj,hr⟩ := center_seed_average seed d hq τ
  rw [centerTailCost_neg] at hr
  have hh := integral_mono (integrable_const (μ := seed.law) (2*L)) (hi.add hj)
    (fun s => by
      obtain ⟨δ,mδ,bδ,he⟩ := noFeedback_decoder seed d hd s
      have hu := h (d.first s) δ mδ bδ
      simp only [Pi.add_apply,he]
      linarith)
  rw [integral_add' hi hj,integral_const,probReal_univ,one_smul] at hh
  linarith

theorem center_minimax (hp : InBand u ε P) (hq : InBand (-u) ε Q)
    (ht : 0 < τ) (hu : 0 < u) (hη : 0 ≤ η) (hc : 0 < centerC m u τ η)
    (h₁ : CenterAlt P u η) (h₂ : CenterAlt Q u η) :
    u^2*centerFloor N m u τ η-centerTailCost u τ ≤ fixedMinimax N m ε := by
  let _ := hp.1
  let _ := hq.1
  apply center_minimax_reduce hp hq
  intro A δ mδ bδ
  simpa only [Fintype.card_fin] using center_fixed_bound ht hu hη hc h₁ h₂ A mδ bδ

end
end V8.RealModel
