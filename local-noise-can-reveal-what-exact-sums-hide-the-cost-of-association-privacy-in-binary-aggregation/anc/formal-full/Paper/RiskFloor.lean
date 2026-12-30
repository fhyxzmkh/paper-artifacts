import Paper.Cor10Bound
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace Paper

open ScalarRisk

/-- A nonnegative rational lower endpoint for the inverse information root
gives a rigorous lower endpoint for the empirical-risk bound. -/
theorem rationalRiskFloor_le_approxScoreBound {n : ℕ} {u r s : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) (hr : 0 ≤ r) (hs : 0 < s) (hsq : s^2 = (n : ℝ))
    (hR : r^2 * ((n : ℝ) * u^2 / (1 - u^2) + (355 / 113 : ℝ)^2) ≤ 1) :
    (1 / 4 : ℝ) * (max 0 (r - 1 / s))^2 ≤ approxScoreBound n u := by
  have hπ : Real.pi ≤ 355 / 113 :=
    Real.pi_lt_d20.le.trans (by norm_num)
  let I := (n : ℝ) * u^2 / (1 - u^2) + Real.pi^2
  have hDen : 0 < 1 - u^2 := by nlinarith
  have hI : 0 < I := by dsimp [I]; positivity
  have hIUpper : I ≤ (n : ℝ) * u^2 / (1 - u^2) + (355 / 113 : ℝ)^2 :=
    add_le_add (le_refl _) (pow_le_pow_left₀ Real.pi_pos.le hπ 2)
  have hinv : r^2 ≤ I⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hI).mpr ((mul_le_mul_of_nonneg_left hIUpper (sq_nonneg r)).trans hR)
  have hInvPos : 0 ≤ I⁻¹ := inv_nonneg.mpr hI.le
  have hRootSq : r^2 ≤ (Real.sqrt I⁻¹)^2 := by
    simpa only [Real.sq_sqrt hInvPos] using hinv
  have hRoot : r ≤ Real.sqrt I⁻¹ := by
    simpa only [abs_of_nonneg hr, abs_of_nonneg (Real.sqrt_nonneg _)] using (sq_le_sq.mp hRootSq)
  unfold approxScoreBound
  change _ ≤ (1 / 4 : ℝ) * (max 0 (Real.sqrt I⁻¹ - 1 / Real.sqrt (n : ℝ)))^2
  rw [← hsq, Real.sqrt_sq hs.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max (le_refl _) (sub_le_sub_right hRoot _)) 2) (by norm_num)

end Paper
