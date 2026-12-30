import Paper.MixedRate
import Paper.RawMomentCoeff
import Paper.ScalarRisk.Channel

set_option autoImplicit false
set_option maxRecDepth 2048

namespace Paper

open scoped BigOperators

noncomputable def quantitativeMomentConstant (ε : ℝ) : ℝ :=
  2*rawMomentFactor*mixedOrderConstant ε

theorem quantitativeMomentConstant_pos (ε : ℝ) : 0 < quantitativeMomentConstant ε := by
  have h := mixedOrderConstant_pos ε
  unfold quantitativeMomentConstant rawMomentFactor
  positivity

/-- Both quantitative moment inequalities of Appendix B.2, with one
constant depending only on the privacy budget. -/
theorem quantitative_moment_extraction (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T n h : ℕ), 2 ≤ h → h ≤ T → T ≤ n → ∀ (Q : Channel T) (μ : Fin T → ℝ),
        PureLDP Q ε → ∀ hcal : Calibrated Q μ, D Q n ≤ 1/8 →
        let B := C^h*(h : ℝ)^(10*h) *
          ((n : ℝ)^((h : ℝ)/2-1)*D Q n + (n : ℝ)^(-(31 : ℝ)*(h : ℝ)))
        (∀ j : ℕ, 2 ≤ j → j ≤ h → |scaledMixedMomentGap Q μ j| ≤ B) ∧
        (Even h →
          |(∑ u, (averagedMask Q).weight u*(normalizedSignSum u)^h) -
            (∑ u, (productMask μ (ScalarRisk.calibrated_gain_mem_Icc hcal)).weight u*
              (normalizedSignSum u)^h)| ≤ B) := by
  refine ⟨quantitativeMomentConstant ε, quantitativeMomentConstant_pos ε, ?_⟩
  intro T n h hh hhT hTn Q μ hQ hcal hD
  let A := (n : ℝ)^((h : ℝ)/2-1)*D Q n + (n : ℝ)^(-(31 : ℝ)*(h : ℝ))
  let C₀ := mixedOrderConstant ε
  let C := quantitativeMomentConstant ε
  have hC₀ := mixedOrderConstant_pos ε
  have hC := quantitativeMomentConstant_pos ε
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (D_mem_unitInterval Q n).1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hscale : 1 ≤ 2*rawMomentFactor := by
    unfold rawMomentFactor
    nlinarith [Real.one_le_exp_iff.2 (show (0 : ℝ) ≤ 1/2 by norm_num)]
  have hCC : C₀ ≤ C := le_mul_of_one_le_left hC₀.le hscale
  have hg (j : ℕ) (hj : 2 ≤ j) (hjh : j ≤ h) :
      |scaledMixedMomentGap Q μ j| ≤ C₀^h*(h : ℝ)^(5*h)*A :=
    scaledMixedMomentGap_growing Q hcal hQ (by omega) (by omega) hh (by omega) hjh hD
  dsimp only
  change (∀ j : ℕ, 2 ≤ j → j ≤ h → |scaledMixedMomentGap Q μ j| ≤ C^h*(h : ℝ)^(10*h)*A) ∧ _
  constructor
  · intro j hj hjh
    exact (hg j hj hjh).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hC₀.le hCC _) (pow_le_pow_right₀ hh₁ (by omega))
          (by positivity) (by positivity)) hA)
  · intro _
    refine (rawMomentGap_le_of_distinctMomentGap Q hcal (ScalarRisk.calibrated_gain_mem_Icc hcal)
      (by omega) hh hhT
      (show 0 ≤ C₀^h*(h : ℝ)^(5*h)*A from by positivity) hg).trans ?_
    change _ ≤ C^h*(h : ℝ)^(10*h)*A
    calc
      _ = C^h*(h : ℝ)^(6*h)*A := by
        unfold C quantitativeMomentConstant
        rw [mul_pow, show 6*h = h+5*h by omega, pow_add]
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh₁ (by omega)) (by positivity)) hA

end Paper

