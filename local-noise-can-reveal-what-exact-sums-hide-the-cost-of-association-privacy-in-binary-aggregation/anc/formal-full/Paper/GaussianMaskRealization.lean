import Paper.GaussianDiscreteRealization
import Paper.GaussianInteriorSmoothing
import Paper.Subcube

set_option autoImplicit false

namespace Paper

open Set Filter Topology
open scoped BigOperators

/-- Achievability of the Gaussian gain by pure-LDP exchangeable masks,
with exact independence on every subcube up to the fixed order. -/
theorem gaussianMomentCapacity_achievable_masks {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 (gaussianMomentCapacity k (Real.exp ε))) ∧
      ∀ᶠ T : ℕ in atTop, ∃ q : MaskLaw T,
        q.PermutationInvariant ∧ PureLDP q.channel ε ∧
        Calibrated q.channel (fun _ => m T/Real.sqrt T) ∧
        (∀ I : Finset (Fin T), I.card ≤ k → q.moment I = (m T/Real.sqrt T)^I.card) ∧
        ∀ (I : Finset (Fin T)) (y : Row T), I.card ≤ k →
          q.cylinderMass I y = ∏ t ∈ I, (1+(m T/Real.sqrt T)*sign (y t))/2 := by
  have hR : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  obtain ⟨m,hm,he⟩ := diagonal_gaussian_layer_masks hk hε.le
    (gaussianMomentCapacity_pos_and_isGreatest hk hR).1 (fun a ha =>
      gaussianMomentCurve_interior_of_lt_capacity hk hR ha.1 ha.2)
  refine ⟨m,hm,?_⟩
  filter_upwards [he,eventually_ge_atTop k] with T h hkT
  obtain ⟨hmT,q,hq,hQP,hMom⟩ := h
  have hG (t : Fin T) : q.gain t = m T/Real.sqrt T := by
    simpa [MaskLaw.gain] using hMom {t} (by simpa only [Finset.card_singleton] using (show 1 ≤ k by omega))
  have hcal : Calibrated q.channel (fun _ => m T/Real.sqrt T) := by
    apply (q.channel_calibrated_iff _).2
    intro t
    exact ⟨div_pos hmT.1 (Real.sqrt_pos.mpr (by exact_mod_cast hk.trans_le hkT)), hG t⟩
  refine ⟨q,hq,hQP,hcal,hMom,?_⟩
  intro I y hI
  calc
    _ = ∏ t ∈ I, (1+q.gain t*sign (y t))/2 := by
      apply q.cylinderMass_eq_prod_of_moments
      intro J hJ
      rw [hMom J ((Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans hI)]
      simp only [hG,Finset.prod_const]
    _ = _ := by simp only [hG]

end Paper

