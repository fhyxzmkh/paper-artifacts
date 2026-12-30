import Paper.FeedbackSmoothing

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem fairAux_of_density_lower (q : MaskLaw T) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (hq : ∀ u, β ≤ q.density u) : Nonempty (FairAuxOf q β) := by
  have hcard : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  have hl (u : Row T) : β * (uniformMask T).weight u ≤ q.weight u := by
    have hc : 0 < (Fintype.card (Row T) : ℝ) := by positivity
    have hh := hq u
    unfold MaskLaw.density at hh
    change β * (1 / (Fintype.card (Row T) : ℝ)) ≤ q.weight u
    rw [mul_one_div, div_le_iff₀ hc]
    simpa only [mul_comm] using hh
  let p : MaskLaw T :=
    { weight := fun u => (q.weight u - β * (uniformMask T).weight u) / (1 - β)
      nonneg := fun u => div_nonneg (sub_nonneg.2 (hl u)) (sub_pos.2 hβ').le
      mass := by
        simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
          q.mass, (uniformMask T).mass, mul_one]
        exact div_self (sub_pos.2 hβ').ne' }
  apply uniform_row_mixture_has_fairAux q p β ⟨hβ, hβ'.le⟩
  intro u
  change q.weight u = β * (uniformMask T).weight u +
    (1 - β) * ((q.weight u - β * (uniformMask T).weight u) / (1 - β))
  rw [mul_div_cancel₀ _ (sub_pos.2 hβ').ne']
  ring

set_option maxHeartbeats 800000 in
/-- The static comparison allows arbitrary positive row densities. -/
theorem vectorSum_smoothing_of_density_lower (q p : MaskLaw T) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hq : ∀ u, β ≤ q.density u) (hp : ∀ u, β ≤ p.density u) :
    TV (pushMass counts (fun u : Matrix n T => ∏ j, q.weight (u j)))
      (pushMass counts (fun u : Matrix n T => ∏ j, p.weight (u j))) ≤
        (n / 2 : ℝ) * Real.sqrt (smoothingEnergy n β q p) := by
  cases n with
  | zero => simp [TV]
  | succ n =>
    exact vectorSum_smoothing_with_fairAux q p β (fairAux_of_density_lower q hβ hβ' hq)
      (fairAux_of_density_lower p hβ hβ' hp)

end Paper
