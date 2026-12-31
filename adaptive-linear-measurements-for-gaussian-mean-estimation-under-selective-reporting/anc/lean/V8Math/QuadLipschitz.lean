import V8Math.QuadBoxMul

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck

theorem phi_unit (x : ℝ) : phi x ≤ 1 := by
  rw [bell_eq,bell]
  exact (mul_le_of_le_one_right (by have := biasUnit_pos;positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans
      (by linarith only [biasUnit_upper])

theorem phi_deriv_bound (x : ℝ) : ‖-(x*phi x)‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (phi_pos _),bell_eq,bell,neg_div,Real.exp_neg,
    ← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he := mul_le_of_le_one_right (abs_nonneg x)
    (by linarith only [biasUnit_upper] : capBiasUnit/2 ≤ 1)
  nlinarith [sq_nonneg (|x|-1),sq_abs x,Real.add_one_le_exp (x^2/2)]

theorem unit_change {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hb : ∀ x, ‖g x‖ ≤ 1) (x y : ℝ) : |f x-f y| ≤ |x-y| := by
  have hh := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => hb z) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs,one_mul] using hh

theorem phi_change (x y : ℝ) : |phi x-phi y| ≤ |x-y| :=
  unit_change dphi phi_deriv_bound x y

theorem Q_change (x y : ℝ) : |Q x-Q y| ≤ |x-y| :=
  unit_change dQ (fun z => by rw [Real.norm_eq_abs,abs_neg,abs_of_pos (phi_pos _)];exact phi_unit z) x y

end QuadCheck

end
end V8.RealModel
