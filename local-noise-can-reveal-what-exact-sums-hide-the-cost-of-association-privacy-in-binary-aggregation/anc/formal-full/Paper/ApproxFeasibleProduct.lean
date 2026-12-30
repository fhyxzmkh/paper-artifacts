import Paper.ApproxCurve
import Paper.DirectInversion
import Paper.FeedbackProduct

set_option autoImplicit false

namespace Paper

/-- The calibrated original approximate-LDP product law, its exact hiding
properties, and the exact direct-inversion risk printed by the replication code. -/
def Table2ApproxProductCertificate (n T : ℕ) (ε g : ℝ) : Prop :=
  ∃ h : 0 ≤ g ∧ g ≤ 1,
    let q := productMask (T := T) (fun _ => g) (fun _ => h)
    ApproxLDP q.channel ε (1/10^10) ∧ Calibrated q.channel (fun _ => g) ∧
      D q.channel n = 0 ∧ Dfb q n = 0 ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain n g)) =
        (1/g^2-1)/(4*(n : ℝ))

theorem table2ApproxProduct_of_curve {n T : ℕ} {ε g : ℝ}
    (hn : 0 < n) (hT : 0 < T) (hg : 0 < g) (hg' : g < 1)
    (hCurve : privacyCurve T ε g ≤ 1/10^10) :
    Table2ApproxProductCertificate n T ε g := by
  let : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hgBounds : 0 ≤ g ∧ g ≤ 1 := ⟨hg.le, hg'.le⟩
  let q := productMask (T := T) (fun _ => g) (fun _ => hgBounds)
  have hInd : IndependentResponse q.channel (fun _ => g) :=
    productMask_independentResponse _ _
  have hCal : Calibrated q.channel (fun _ => g) :=
    productMask_calibrated _ _ (fun _ => hg)
  refine ⟨hgBounds, (hInd.approxLDP_iff_privacyCurve hgBounds ε _).2 hCurve, hCal,
    D_eq_zero_of_independentResponse hInd, productMask_Dfb_eq_zero _ _ (fun _ => hg'), ?_⟩
  rw [invertGain_worstLoss_uniform q.channel hn hg.ne' hCal]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hg.ne', hn']

end Paper
