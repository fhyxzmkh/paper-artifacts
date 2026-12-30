import Paper.SharpFrontierA
import Paper.Subcube

set_option autoImplicit false

namespace Paper

open Filter Asymptotics
open scoped Topology

theorem D_isBigO_of_Dfb {n T : ℕ → ℕ} (q : ∀ j, MaskLaw (T j)) {g : ℕ → ℝ}
    (h : (fun j => Dfb (q j) (n j)) =O[atTop] g) :
    (fun j => D (q j).channel (n j)) =O[atTop] g := by
  refine (IsBigO.of_bound' (g := fun j => Dfb (q j) (n j)) (Eventually.of_forall fun j => ?_)).trans h
  simpa only [Real.norm_of_nonneg ((D_mem_unitInterval _ _).1), Real.norm_of_nonneg (Dfb_nonneg _ _)]
    using D_le_Dfb (q j) (n j)

theorem independent_cylinder_of_gain_moments {T h : ℕ} (q : MaskLaw T) {μ : ℝ} (hh : 1 ≤ h)
    (hMom : ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = μ^I.card)
    (I : Finset (Fin T)) (y : Row T) (hI : I.card ≤ h) :
    q.cylinderMass I y = ∏ t ∈ I, (1+q.gain t * sign (y t))/2 := by
  apply q.cylinderMass_eq_prod_of_moments
  intro J hJ
  have hGain (t : Fin T) : q.gain t = μ := by
    simpa only [MaskLaw.moment_singleton, Finset.card_singleton, pow_one] using
      hMom {t} (by simpa only [Finset.card_singleton] using hh)
  rw [hMom J ((Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans hI)]
  simp only [hGain, Finset.prod_const]


theorem highInformation_first_power_independent {n T : ℕ → ℕ} {ε γ B a : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B) (ha : a ≤ 1/2)
    (hTpos : ∀ j, 0 < T j) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) (mode : DecoderMode) :
    let C : ℝ := 1/(4*(gaussianMomentValue ε 1)^2)
    (∀ Q : (j : ℕ) → Channel (T j), (∀ j, mode.admissible (Q j) ε γ B) →
      (C : EReal) ≤ liminf (fun j => ((((n j : ℝ)/T j)*mode.risk (n j) (Q j) : ℝ) : EReal)) atTop) ∧
    ∃ q : ∀ j, MaskLaw (T j),
      (∀ j, mode.admissible (q j).channel ε γ B) ∧
      (∀ j (I : Finset (Fin (T j))) (y : Row (T j)), I.card ≤ 2 →
        (q j).cylinderMass I y = ∏ t ∈ I, (1+(q j).gain t * sign (y t))/2) ∧
      (fun j => D (q j).channel (n j)) =O[atTop] (fun j => (n j : ℝ)^(-a)) ∧
      Tendsto (fun j => ((n j : ℝ)/T j)*mode.risk (n j) (q j).channel) atTop (𝓝 C) := by
  obtain ⟨hLower,q,m,hQ,hMom,hD,hLim⟩ :=
    highInformation_first_power_frontier hε hγ hγ₁ hB ha hTpos hn hT hr mode
  exact ⟨hLower,q,hQ,fun j => independent_cylinder_of_gain_moments (q j) (by norm_num)
    (hMom j),D_isBigO_of_Dfb q hD,hLim⟩

end Paper

