import Paper.ResidualConditional
import Paper.ResidualMixture

set_option autoImplicit false

namespace Paper

variable {m T : ℕ} {β : ℝ} {r : Fin (m + 1) → MaskLaw T}

/-- One-row feedback smoothing with independent, possibly heterogeneous background rows. -/
theorem oneRow_feedback_smoothing (q p : MaskLaw T)
    (i : Fin (m + 1)) (aux : ∀ j : Fin m, FairAuxOf (r (i.succAbove j)) β)
    (a : FeedbackRule (m + 1) T) :
    TV (independentMaskTranscriptMass (Function.update r i q) a)
      (independentMaskTranscriptMass (Function.update r i p) a) ≤
      Real.sqrt (smoothingEnergy (m + 1) β q p) / 2 := by
  apply independentMaskTranscriptMass_one_row_of_fixedResidual q p i aux a
  intro u
  let b := residualWithMarkedFair i u
  have hi (t : Fin T) : b i t = none := by simp [b]
  have hv := conditionalResidual_TV a b i hi q p
  have hc (t : Fin T) : fairCellCount b t =
      1 + (ScalarRisk.bitCount (fun j => decide (u j t = none))).val := by
    rw [fairCellCount, Fintype.card_subtype]
    exact residualWithMarkedFair_count i u t
  change TV (conditionalResidualMass a b i q) (conditionalResidualMass a b i p) ≤ _
  unfold latentWalshEnergy
  simpa only [hc, Nat.cast_add, Nat.cast_one, one_div] using hv

end Paper
