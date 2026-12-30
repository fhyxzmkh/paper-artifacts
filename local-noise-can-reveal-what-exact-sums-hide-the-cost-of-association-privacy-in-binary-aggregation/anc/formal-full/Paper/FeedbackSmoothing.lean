import Paper.OneRowSmoothing
import Paper.SmoothingStatic

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {m T : ℕ}

/-- Lemma 7 for row laws that admit the specified common fair-component fraction. -/
theorem feedback_smoothing_with_fairAux (q p : MaskLaw T) (β : ℝ)
    (hq : Nonempty (FairAuxOf q β)) (hp : Nonempty (FairAuxOf p β))
    (a : FeedbackRule (m + 1) T) :
    TV (transcriptMass q a) (transcriptMass p a) ≤
      (((m + 1 : ℕ) : ℝ) / 2) * Real.sqrt (smoothingEnergy (m + 1) β q p) := by
  classical
  apply feedback_smoothing_from_one_row q p β a
  intro i r hr
  have hAux (j : Fin m) : Nonempty (FairAuxOf (r (i.succAbove j)) β) := by
    rcases hr (i.succAbove j) with hj | hj
    · rw [hj]
      exact hq
    · rw [hj]
      exact hp
  exact oneRow_feedback_smoothing q p i (fun j => Classical.choice (hAux j)) a

/-- Lemma 7 specialized to vector sums of arbitrary admissible row distributions,
without using calibration. Counts and sign sums encode the same observation. -/
theorem vectorSum_smoothing_with_fairAux (q p : MaskLaw T) (β : ℝ)
    (hq : Nonempty (FairAuxOf q β)) (hp : Nonempty (FairAuxOf p β)) :
    TV (pushMass counts (fun u : Matrix (m + 1) T => ∏ i, q.weight (u i)))
      (pushMass counts (fun u : Matrix (m + 1) T => ∏ i, p.weight (u i))) ≤
        (((m + 1 : ℕ) : ℝ) / 2) * Real.sqrt (smoothingEnergy (m + 1) β q p) := by
  let a : FeedbackRule (m + 1) T := staticRule (fun _ _ => true)
  have h := feedback_smoothing_with_fairAux q p β hq hp a
  rw [← independentMaskTranscriptMass_const q a, ← independentMaskTranscriptMass_const p a] at h
  simpa only [a, independentMaskTranscriptMass_static_true] using h

end Paper
