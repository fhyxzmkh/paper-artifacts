import FaceAux
import Truncated
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Paper Sprint
namespace Positive
variable {m T : ℕ} {β : ℝ} {r : Fin (m+1) → MaskLaw T}

theorem step (q p : MaskLaw T) (hb : β ∈ Set.Icc (0:ℝ) 1)
    (i : Fin (m+1)) (aux : ∀ j : Fin m, FairAuxOf (r (i.succAbove j)) β)
    (a : FeedbackRule (m+1) T) :
    TV (independentMaskTranscriptMass (Function.update r i q) a)
      (independentMaskTranscriptMass (Function.update r i p) a) ≤
    cost q p m β + T * Real.exp (-(m*β)/12) := by
  rw [independentMaskTranscriptMass_eq_residual_mixture q i aux a,
    independentMaskTranscriptMass_eq_residual_mixture p i aux a]
  refine truncate_mixture q p hb (residualLatentWeight i aux)
    (residualLatentWeight_nonneg i aux) (residualLatentWeight_sum i aux)
    (fun u t => ScalarRisk.bitCount (fun j => decide (u j t = none))) _ _
    (residualLatentWeight_count_binomial i aux) ?_ ?_
  · intro u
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
  · intro u
    exact (TV_pushMass_le (transcript a) (markedCompletionWeight q i u)
      (markedCompletionWeight p i u)).trans (TV_le_one_of_mass _ _
      (markedCompletionWeight_nonneg _ _ _) (markedCompletionWeight_nonneg _ _ _)
      (markedCompletionWeight_sum _ _ _) (markedCompletionWeight_sum _ _ _))

theorem smooth {γ : ℝ} {Q : Channel T} (q p : MaskLaw T) (h : Faces Q γ)
    (hγ : 0 < γ) (hb : 0 < β) (hu : β*γ ≤ 1)
    (hq : ∀ y, β * uniformAverage Q y ≤ q.weight y)
    (hp : ∀ y, β * uniformAverage Q y ≤ p.weight y) :
    TV (pushMass counts (fun u : Paper.Matrix (m + 1) T => ∏ i, q.weight (u i)))
      (pushMass counts (fun u : Paper.Matrix (m + 1) T => ∏ i, p.weight (u i))) ≤
      ((m+1:ℕ):ℝ) * (cost q p m (β*γ) + T * Real.exp (-(m*(β*γ))/12)) := by
  let a : FeedbackRule (m+1) T := staticRule (fun _ _ => true)
  have e : TV (transcriptMass q a) (transcriptMass p a) ≤
      ((m+1:ℕ):ℝ) * (cost q p m (β*γ) + T * Real.exp (-(m*(β*γ))/12)) := by
    apply transcriptMass_le_of_one_row
    intro i r hr
    have aux (j : Fin m) : Nonempty (FairAuxOf (r (i.succAbove j)) (β*γ)) := by
      rcases hr (i.succAbove j) with hj|hj
      · rw [hj];exact face_aux q hγ hb h hq
      · rw [hj];exact face_aux p hγ hb h hp
    exact step q p ⟨(mul_pos hb hγ).le,hu⟩ i (fun j => Classical.choice (aux j)) a
  rw [← independentMaskTranscriptMass_const q a,← independentMaskTranscriptMass_const p a] at e
  simpa only [a,independentMaskTranscriptMass_static_true] using e

#print axioms smooth
end Positive
