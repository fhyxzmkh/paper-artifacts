import Paper.DiscreteHermiteBody

set_option autoImplicit false

namespace Paper

open MeasureTheory Set

theorem mem_discreteHermiteMomentBody_iff {T k : ℕ} {R : ℝ} (x : Fin k → ℝ) :
    x ∈ discreteHermiteMomentBody T k R ↔
      ∃ w : Fin (T+1) → ℝ, (∀ i, w i ∈ Icc (1 : ℝ) R) ∧
        ∀ j : Fin k, x j = weightedDiscreteHermite T (j.val+1) w := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,(layerReference_ae_iff T _).1 hw,fun j => l2MomentVector_eq_weightedDiscreteHermite T k w j⟩
  · rintro ⟨w,hw,hx⟩
    let h := layerReference_memLp T 2 w
    let z := h.toLp w
    have he : (z : Fin (T+1) → ℝ) = w :=
      funext ((layerReference_ae_iff T _).1 h.coeFn_toLp)
    refine ⟨z,(layerReference_ae_iff T _).2 (fun i => by
      change (z : Fin (T+1) → ℝ) i ∈ _
      rw [he]
      exact hw i),?_⟩
    funext j
    rw [l2MomentVector_eq_weightedDiscreteHermite,he, hx j]

end Paper

