import Paper.ExactBudget
import Paper.Feedback

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem productMask_weight_pos (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hlt : ∀ t, μ t < 1) (u : Row T) : 0 < (productMask μ hμ).weight u := by
  change 0 < ∏ t, if u t = true then truthProb (μ t) else 1 - truthProb (μ t)
  apply Finset.prod_pos
  intro t _
  unfold truthProb
  split <;> linarith [(hμ t).1, hlt t]

/-- Product randomized response gives the same feedback transcript law on rules
with equal raw totals at every common public prefix. -/
theorem productMask_Dfb_eq_zero (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hlt : ∀ t, μ t < 1) : Dfb (productMask μ hμ) n = 0 :=
  Dfb_eq_zero_of_D_eq_zero _ (productMask_weight_pos μ hμ hlt) n
    (D_eq_zero_of_independentResponse (productMask_independentResponse μ hμ))

theorem equalGainMask_Dfb_eq_zero {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    Dfb (equalGainMask hε hT) n = 0 :=
  productMask_Dfb_eq_zero _ _ (fun _ => (equalGain_bounds hε hT).2)

end Paper
