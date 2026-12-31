import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

/-- The bounded-action function \(F_\theta(w)\) used in the binary gain identity. -/
def projectedGain (θ ψ w : ℝ) :=
  2 * ∫ z in (0:ℝ)..w, √(1-z^2)*exp (ψ-θ*artanh z)

private theorem projected_gain_endpoint_integrand {θ z : ℝ}
    (hθ : θ = -1 ∨ θ = 1) (hz : z ∈ Ioo (-1:ℝ) 1) :
    √(1-z^2)*exp (0-θ*artanh z) = 1-θ*z := by
  have hsq : 0 < 1-z^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr (abs_lt.mpr hz))
  have hs := (sqrt_pos_of_pos hsq).ne'
  rcases hθ with rfl | rfl
  · rw [zero_sub, neg_one_mul, neg_neg, ← cosh_add_sinh, cosh_artanh hz, sinh_artanh hz]
    field_simp [hs]
    ring
  · rw [zero_sub, one_mul, ← cosh_sub_sinh, cosh_artanh hz, sinh_artanh hz]
    field_simp [hs]

/-- The exact endpoint payoffs of the binary path, including both extreme actions. -/
theorem projected_gain_endpoint {θ w : ℝ} (hθ : θ = -1 ∨ θ = 1) (hw : w ∈ Icc (-1:ℝ) 1) :
    projectedGain θ 0 w = 2*w-θ*w^2 := by
  have he (a : ℝ) : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ a := by simp [ae_iff]
  have hsub : uIcc (0:ℝ) w ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc (by norm_num) hw
  have h := intervalIntegral.integral_congr_ae
    (f := fun z => √(1-z^2)*exp (0-θ*artanh z)) (g := fun z => 1-θ*z)
    (μ := volume) (a := 0) (b := w) (by
      filter_upwards [he (-1), he 1] with z h₁ h₂ hz
      have hz' := hsub (uIoc_subset_uIcc hz)
      exact projected_gain_endpoint_integrand hθ
        ⟨lt_of_le_of_ne hz'.1 h₁.symm, lt_of_le_of_ne hz'.2 h₂⟩)
  have hi : IntervalIntegrable (fun x : ℝ => θ*x) volume 0 w :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  unfold projectedGain
  rw [h, intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul, mul_one, zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  ring

end
end V8.RealModel
