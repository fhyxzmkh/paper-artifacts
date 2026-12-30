import Paper.SmoothingApplication

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

/-- Constant positive raw signs make the feedback experiment the ordinary count of positive reports. -/
theorem transcript_static_true_eq_counts (u : Matrix n T) :
    transcript (staticRule (fun (_ : Fin n) (_ : Fin T) => true)) u = counts u := by
  have hm : maskMatrix (fun (_ : Fin n) (_ : Fin T) => true) u = u := by
    funext i t
    change Bool.xor (Bool.xor true (u i t)) true = u i t
    cases u i t <;> decide
  funext t
  rw [transcript_apply, rawOnPath_static, hm]

/-- Independent row distributions, with no calibration assumption, can be used in the ordinary
vector-sum specialization of the one-row comparison. -/
theorem independentMaskTranscriptMass_static_true (r : Fin n → MaskLaw T) :
    independentMaskTranscriptMass r (staticRule (fun (_ : Fin n) (_ : Fin T) => true)) =
      pushMass counts (fun u : Matrix n T => ∏ i, (r i).weight (u i)) := by
  unfold independentMaskTranscriptMass
  rw [show (transcript (staticRule (fun (_ : Fin n) (_ : Fin T) => true))) = counts from
    funext transcript_static_true_eq_counts]

theorem vectorSum_smoothing_from_one_row (q p : MaskLaw T) (β : ℝ)
    (hstep : ∀ (i : Fin n) (r : Fin n → MaskLaw T), (∀ j, r j = q ∨ r j = p) →
      TV (pushMass counts (fun u : Matrix n T => ∏ j, ((Function.update r i q) j).weight (u j)))
        (pushMass counts (fun u : Matrix n T => ∏ j, ((Function.update r i p) j).weight (u j))) ≤
          Real.sqrt (smoothingEnergy n β q p) / 2) :
    TV (pushMass counts (fun u : Matrix n T => ∏ j, q.weight (u j)))
      (pushMass counts (fun u : Matrix n T => ∏ j, p.weight (u j))) ≤
        (n / 2 : ℝ) * Real.sqrt (smoothingEnergy n β q p) := by
  let a := staticRule (fun (_ : Fin n) (_ : Fin T) => true)
  have h := feedback_smoothing_from_one_row q p β a (fun i r hr => by
    simpa only [a, independentMaskTranscriptMass_static_true] using hstep i r hr)
  rw [← independentMaskTranscriptMass_const q a, ← independentMaskTranscriptMass_const p a] at h
  simpa only [a, independentMaskTranscriptMass_static_true] using h

end Paper
