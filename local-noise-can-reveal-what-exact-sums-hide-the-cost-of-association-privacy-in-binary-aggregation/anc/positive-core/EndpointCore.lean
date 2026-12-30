import DesignCore
import Paper.Cor10
import Paper.ExactRate

set_option autoImplicit false
noncomputable section
open Paper Paper.ScalarRisk Sprint
namespace CorePaper

variable {n T : ℕ} {Q : Channel T} {μ : Fin T → ℝ} {ε δ₀ : ℝ}

/-- At exact hiding all eligible channels have the same joint and coordinate
risk for their given gains. No output condition is needed. -/
theorem exact_form (ht : 0 < T) (hc : Calibrated Q μ) (hi : IndependentResponse Q μ) :
    Faces Q 1 ∧ jointRisk n Q = coordinateRisk n Q ∧
      coordinateRisk n Q = ⨆ i, Rn n (μ i) := by
  have hm := ScalarRisk.calibrated_gain_mem_Icc hc
  have heq := hi.eq_productMask hm
  have hc' : Calibrated (productMask μ hm).channel μ := heq ▸ hc
  rw [heq]
  exact ⟨(old_implies_faces_and_fourth zero_le_one
    ((productMask μ hm).channel_regular le_rfl (le_refl 1))).1,
    (jointRisk_mask_eq_max ht hc').trans (coordinateRisk_calibrated_eq_max ht hc').symm,
    coordinateRisk_calibrated_eq_max ht hc'⟩

theorem exact_pure (he : 0 < ε) (ht : 0 < T) (hn : 2 ≤ n) :
    (∀ q : Channel T, q ∈ admissibleChannels n T ε 0 →
      Faces q 1 ∧ jointRisk n q = coordinateRisk n q ∧
      Rn n (Real.tanh (ε/(2*(T:ℝ)))) ≤ jointRisk n q) ∧
    ∃ q : MaskLaw T, q.channel ∈ admissibleChannels n T ε 0 ∧ Dfb q n = 0 ∧
      jointRisk n q.channel = Rn n (Real.tanh (ε/(2*(T:ℝ)))) ∧
      coordinateRisk n q.channel = Rn n (Real.tanh (ε/(2*(T:ℝ)))) := by
  refine ⟨?_,equalGainMask he ht,equalGainMask_admissible n he ht le_rfl,
    equalGainMask_Dfb_eq_zero he ht,equalGainMask_risk he ht⟩
  rintro q ⟨hp,⟨m,hc⟩,hd⟩
  have hz := le_antisymm hd (D_mem_unitInterval _ _).1
  have h := exact_form (n:=n) ht hc (independentResponse_of_D_eq_zero hn hc hp hz)
  exact ⟨h.1,h.2.1,(equalGainMask_risk he ht).1.symm.trans_le
    (proposition8_optimal_equalGain he ht hn hc hp hz).1⟩

theorem exact_approx (he : 0 < ε) (ht : 0 < T) (hn : 2 ≤ n)
    (hd : 0 ≤ δ₀) (hd' : δ₀ < 1) :
    (∀ q : Channel T, ∀ m, Calibrated q m → ApproxLDP q ε δ₀ → D q n = 0 →
      Faces q 1 ∧ jointRisk n q = coordinateRisk n q ∧
      Rn n (approxOptimalGain T ε δ₀) ≤ jointRisk n q) ∧
    ∃ q : MaskLaw T, Calibrated q.channel (fun _ => approxOptimalGain T ε δ₀) ∧
      ApproxLDP q.channel ε δ₀ ∧ D q.channel n = 0 ∧ Dfb q n = 0 ∧
      jointRisk n q.channel = Rn n (approxOptimalGain T ε δ₀) ∧
      coordinateRisk n q.channel = Rn n (approxOptimalGain T ε δ₀) := by
  constructor
  · intro q m hc hp hz
    have hi := (D_eq_zero_iff_independentResponse_of_approxLDP hn hc hp hd').mp hz
    have h := exact_form (n:=n) ht hc hi
    exact ⟨h.1,h.2.1,corollary10_exact_minimax ht hn he hd hd' hc hp hz⟩
  · have hc := approxOptimalMask_calibrated ht he hd hd'
    have hp := approxOptimalMask_exact_private (n:=n) (T:=T) he.le hd
    have h := exact_form (n:=n) ht hc (approxOptimalMask_independentResponse he.le hd)
    have hj := approxOptimalMask_jointRisk (n:=n) ht he hd hd'
    refine ⟨_,hc,hp.1,hp.2,?_,hj,h.2.1.symm.trans hj⟩
    exact productMask_Dfb_eq_zero _ _ (fun _ => (approxOptimalGain_bounds ht he hd hd').2)

#print axioms exact_pure
#print axioms exact_approx
end CorePaper
end
