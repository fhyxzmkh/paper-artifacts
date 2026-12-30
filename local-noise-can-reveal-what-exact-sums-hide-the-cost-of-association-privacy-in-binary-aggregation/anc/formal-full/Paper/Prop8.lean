import Paper.ExactBudget
import Paper.ScalarRisk

set_option autoImplicit false

namespace Paper

open ScalarRisk

variable {n T : ℕ}

/-- Both decoder classes achieve the scalar risk at the equal-gain response. -/
theorem equalGainMask_risk {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    jointRisk n (equalGainMask hε hT).channel = Rn n (equalGain ε T) ∧
    coordinateRisk n (equalGainMask hε hT).channel = Rn n (equalGain ε T) := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hCal := equalGainMask_calibrated hε hT
  rw [jointRisk_mask_eq_max hT hCal, coordinateRisk_calibrated_eq_max hT hCal]
  simp

/-- The equal-gain product response minimizes worst-coordinate squared risk over the
calibrated pure-LDP channels with exact hiding, even for a joint decoder. -/
theorem proposition8_optimal_equalGain {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) (hn : 2 ≤ n)
    {Q : Channel T} {μ : Fin T → ℝ} (hCal : Calibrated Q μ) (hPriv : PureLDP Q ε)
    (hD : D Q n = 0) :
    jointRisk n (equalGainMask hε hT).channel ≤ jointRisk n Q ∧
    coordinateRisk n (equalGainMask hε hT).channel ≤ coordinateRisk n Q := by
  have hInd := independentResponse_of_D_eq_zero hn hCal hPriv hD
  have hμ (t : Fin T) : 0 < μ t ∧ μ t < 1 :=
    ⟨(hCal t).1, calibrated_gain_lt_one_of_pureLDP hCal hPriv t⟩
  have hBudget := (hInd.pureLDP_iff ε hμ).mp hPriv
  obtain ⟨t, ht⟩ := min_gain_le_equalGain hε hT hμ hBudget
  have hM : Rn n (equalGain ε T) ≤ Rn n (μ t) :=
    Rn_monotone (hμ t).1.le ht (equalGain_bounds hε hT).2.le
  have hSup : Rn n (μ t) ≤ ⨆ s : Fin T, Rn n (μ s) :=
    le_ciSup (Set.finite_range (fun s : Fin T => Rn n (μ s))).bddAbove t
  have hLower := hM.trans hSup
  let hp : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1 := fun t => ⟨(hμ t).1.le, (hμ t).2.le⟩
  have hQ := hInd.eq_productMask hp
  have hMaskCal : Calibrated (productMask μ hp).channel μ := hQ ▸ hCal
  have hJoint := jointRisk_mask_eq_max (n := n) hT hMaskCal
  rw [← hQ] at hJoint
  have hCo := coordinateRisk_calibrated_eq_max (n := n) hT hCal
  obtain ⟨hJ0, hC0⟩ := equalGainMask_risk (n := n) hε hT
  exact ⟨hJ0.le.trans (hLower.trans_eq hJoint.symm),
    hC0.le.trans (hLower.trans_eq hCo.symm)⟩

end Paper
