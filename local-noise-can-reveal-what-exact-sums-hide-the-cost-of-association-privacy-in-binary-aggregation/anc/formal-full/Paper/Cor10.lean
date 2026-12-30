import Paper.ApproxCurve
import Paper.ScalarRisk

set_option autoImplicit false

namespace Paper

open ScalarRisk

variable {n T : ℕ}

theorem approxOptimalMask_jointRisk {ε δ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hδ' : δ < 1) :
    jointRisk n (approxOptimalMask (T := T) hε.le hδ).channel =
      Rn n (approxOptimalGain T ε δ) := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [jointRisk_mask_eq_max hT (approxOptimalMask_calibrated hT hε hδ hδ')]
  simp

/-- The minimax-risk identity in Corollary 10. The bound via the score
inequality is separate. -/
theorem corollary10_exact_minimax {ε δ : ℝ} (hT : 0 < T) (hn : 2 ≤ n) (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) {Q : Channel T} {μ : Fin T → ℝ} (hCal : Calibrated Q μ)
    (hPriv : ApproxLDP Q ε δ) (hD : D Q n = 0) :
    Rn n (approxOptimalGain T ε δ) ≤ jointRisk n Q := by
  classical
  have hInd := (D_eq_zero_iff_independentResponse_of_approxLDP hn hCal hPriv hδ').mp hD
  have hlt := calibrated_gain_lt_one_of_approxLDP hCal hPriv hδ'
  have hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1 := fun t => ⟨(hCal t).1.le, (hlt t).le⟩
  let s := Finset.univ.image μ
  have hs : s.Nonempty := ⟨μ ⟨0, hT⟩, Finset.mem_image_of_mem μ (Finset.mem_univ _)⟩
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  have hmin (r : Fin T) : μ t ≤ μ r := by
    rw [ht]
    exact Finset.min'_le s _ (Finset.mem_image_of_mem μ (Finset.mem_univ r))
  let P := (productMask (T := T) (fun _ => μ t) (fun _ => hμ t)).channel
  have hP : IndependentResponse P (fun _ => μ t) := productMask_independentResponse _ _
  have hPPriv : ApproxLDP P ε δ := hInd.approxLDP_lowerGain hP hPriv
    (fun r => (hCal r).1) (fun r => ⟨(hμ t).1, hmin r⟩)
  have hCurve := (hP.approxLDP_iff_privacyCurve (hμ t) ε δ).mp hPPriv
  have hGreat := approxOptimalGain_isGreatest (T := T) hε.le hδ
  have hle : μ t ≤ approxOptimalGain T ε δ := hGreat.2 ⟨hμ t, hCurve⟩
  have hRm := (Rn_monotone (n := n) (hμ t).1 hle hGreat.1.1.2)
  have hSup : Rn n (μ t) ≤ ⨆ r : Fin T, Rn n (μ r) :=
    le_ciSup (Set.finite_range (fun s : Fin T => Rn n (μ s))).bddAbove t
  have hQ := hInd.eq_productMask hμ
  have hMaskCal : Calibrated (productMask μ hμ).channel μ := hQ ▸ hCal
  have hJ := jointRisk_mask_eq_max (n := n) hT hMaskCal
  rw [← hQ] at hJ
  exact (hRm.trans hSup).trans_eq hJ.symm

theorem corollary10_minimum_risk {ε δ : ℝ} (hT : 0 < T) (hn : 2 ≤ n) (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    IsLeast {r : ℝ | ∃ (Q : Channel T) (μ : Fin T → ℝ),
      Calibrated Q μ ∧ ApproxLDP Q ε δ ∧ D Q n = 0 ∧ r = jointRisk n Q}
      (Rn n (approxOptimalGain T ε δ)) := by
  let q := approxOptimalMask (T := T) hε.le hδ
  have hp := approxOptimalMask_exact_private (n := n) (T := T) hε.le hδ
  refine ⟨⟨q.channel, fun _ => approxOptimalGain T ε δ,
    approxOptimalMask_calibrated hT hε hδ hδ', hp.1, hp.2,
    (approxOptimalMask_jointRisk hT hε hδ hδ').symm⟩, ?_⟩
  rintro r ⟨Q, μ, hCal, hPriv, hD, rfl⟩
  exact corollary10_exact_minimax hT hn hε hδ hδ' hCal hPriv hD

end Paper
