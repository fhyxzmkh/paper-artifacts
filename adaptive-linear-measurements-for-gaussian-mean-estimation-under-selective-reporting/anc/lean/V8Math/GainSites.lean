import V8Math.GainInputRisk
import V8Math.SiteSplit
import V8Math.SubsetAccess

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev GainSite (n k j : ℕ) := Fin n ⊕ ((Fin k × Fin 3) ⊕ Fin j)
abbrev GainSlot (k j : ℕ) := Option (Fin k ⊕ Fin j) ⊕ Fin k

theorem gain_site_card (n k j : ℕ) : Fintype.card (GainSite n k j) = n+3*k+j := by
  simp only [GainSite,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

theorem gain_slot_card (k j : ℕ) : Fintype.card (GainSlot k j) = 1+2*k+j := by
  simp only [GainSlot,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
  ring

variable {n k j : ℕ}

def gainInputs (μ : ℝ) (y : GainSite n k j → ℝ) : GainInputs n k j :=
  (fun i => y (.inl i)-μ,
    fun i => finTriple fun a => y (.inr (.inl (i,a)))-μ,
    fun i => y (.inr (.inr i))-μ)

theorem gainTriples_law (Q : Measure ℝ) [IsProbabilityMeasure Q] (k : ℕ) :
    MeasurePreserving (fun y : Fin k × Fin 3 → ℝ => fun i => finTriple fun a => y (i,a))
      (Measure.pi (fun _ => Q)) (copies (groupLaw Q Q Q) k) := by
  have hp := measurePreserving_pi (fun _ : Fin k => Measure.pi fun _ : Fin 3 => Q)
    (fun _ => groupLaw Q Q Q) (f := fun _ => finTriple) (fun _ => finTriple_law Q)
  exact hp.comp (curry_law (Fin k) (Fin 3) Q)

theorem gainInputs_law {P : Measure ℝ} [IsProbabilityMeasure P] {ε μ : ℝ} {h : ℝ → ℝ}
    [IsProbabilityMeasure (shapeLaw ε h)]
    (hm : MeasurePreserving (fun x => x-μ) P (shapeLaw ε h)) (n k j : ℕ) :
    MeasurePreserving (gainInputs μ) (Measure.pi fun _ : GainSite n k j => P)
      (gainInputLaw n k j ε h) := by
  let Q := shapeLaw ε h
  have h₁ := measurePreserving_pi (fun _ : GainSite n k j => P) (fun _ => Q)
    (f := fun _ x => x-μ) (fun _ => hm)
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : GainSite n k j => Q)
  have h₃ := measurePreserving_sumPiEquivProdPi (fun _ : (Fin k × Fin 3) ⊕ Fin j => Q)
  have h₄ := ((gainTriples_law Q k).prod (MeasurePreserving.id (copies Q j))).comp h₃
  exact ((MeasurePreserving.id (pilotLaw n ε h)).prod h₄).comp (h₂.comp h₁)

end
end V8.RealModel
