import Paper.ColoredCumulants

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T j : ℕ}

private theorem abs_rowMean_le (f : Row T → ℝ) :
    |uniformMean f| ≤ uniformMean (fun r => |f r|) := by
  unfold uniformMean
  rw [abs_div, abs_of_nonneg (show 0 ≤ (Fintype.card (Row T) : ℝ) from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem abs_colorMean_le_const (f : (Fin T → Fin j) → ℝ) (hj : 0 < j) {b : ℝ}
    (hb : ∀ c, |f c| ≤ b) : |uniformColorMean f| ≤ b := by
  have hcard : 0 < (j : ℝ)^T := pow_pos (by exact_mod_cast hj) _
  unfold uniformColorMean
  rw [abs_div, abs_of_pos hcard]
  apply (div_le_iff₀ hcard).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun c _ => hb c)).trans_eq ?_)
  simp [Fintype.card_fin, Nat.cast_pow, mul_comm]

/-- A finite mixed moment bound on the target scale after independent signs and colors
have both been averaged out. The assumption is a uniform normalized color-swap bound. -/
theorem scaledMixedMomentGap_le_from_swaps (Q : Channel T) {μ : Fin T → ℝ}
    (hcal : Calibrated Q μ) {ε : ℝ} (hQ : PureLDP Q ε) (hT : 0 < T) (hj : 0 < j)
    {K : ℕ} (hK : j ≤ K) {e : ℝ} (he : 0 ≤ e)
    (hswap : ∀ (c : Fin T → Fin j) (r : Row T), 0 < projectionScale Q (fairDirection r) K →
      ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ j → ∀ d : Fin j, ∀ b b' : Row j,
        |swapDifference (fun b => projectionCumulant (Q.weight (coloredRow c r b))
          (rowProjection (normalizedDirection Q (fairDirection r) K)) ℓ) d b b'| ≤ e) :
    |scaledMixedMomentGap Q μ j| ≤
      ((j : ℝ)^j/(j.factorial : ℝ)) * affineReplacementConstant j (Real.exp ε) e *
        (2*Real.exp (1/2)*Real.sqrt K)^j := by
  let F (c : Fin T → Fin j) (r : Row T) :=
    walshCoeff (fun b => projectionMoment (Q.weight (coloredRow c r b))
      (rowProjection (fairDirection r)) j) Finset.univ - coloredIdealMoment c μ
  let C := affineReplacementConstant j (Real.exp ε) e
  let B := 2*Real.exp (1/2)*Real.sqrt K
  have hC : 0 ≤ C := by unfold C affineReplacementConstant; positivity
  have hK' : 0 < K := hj.trans_le hK
  have hpoint (c : Fin T → Fin j) (r : Row T) :
      |F c r| ≤ C * (projectionScale Q (fairDirection r) K)^j :=
    coloredProjection_walsh_error Q hcal hQ c r hj hK he (hswap c r)
  have hre (c : Fin T → Fin j) : |uniformMean (F c)| ≤ C*B^j := by
    refine (abs_rowMean_le (F c)).trans ?_
    calc
      _ ≤ uniformMean (fun r : Row T => C*(projectionScale Q (fairDirection r) K)^j) := by
        unfold uniformMean
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hpoint c r) (Nat.cast_nonneg _)
      _ ≤ _ := by
        unfold uniformMean
        rw [← Finset.mul_sum, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (uniformMean_fairDirection_projectionScale_power Q hT hK' hK) hC
  have H := abs_colorMean_le_const (fun c => uniformMean (F c)) hj hre
  have hEq : uniformColorMean (fun c => uniformMean (F c)) =
      ((j.factorial : ℝ)/(j : ℝ)^j) * scaledMixedMomentGap Q μ j :=
    full_coloredMoment_average_identity Q μ hj
  rw [hEq, abs_mul] at H
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast hj
  have hp : 0 < (j.factorial : ℝ)/(j : ℝ)^j := div_pos hfac (pow_pos hj₀ _)
  rw [abs_of_pos hp] at H
  have H' : |scaledMixedMomentGap Q μ j| ≤ (C*B^j)/((j.factorial : ℝ)/(j : ℝ)^j) := by
    apply (le_div_iff₀ hp).2
    rw [mul_comm]
    exact H
  exact H'.trans_eq (by
    rw [div_div_eq_mul_div]
    unfold B C
    ring)

end Paper

