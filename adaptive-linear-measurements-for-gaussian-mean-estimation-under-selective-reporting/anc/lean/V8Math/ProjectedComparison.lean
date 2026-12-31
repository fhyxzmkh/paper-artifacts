import V8Math.ProjectedShift

open Real MeasureTheory
open scoped Real
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

private theorem projected_square_completion {Δ T : ℝ} (D : ℝ) (hΔ : 0 < Δ) (hT : 0 ≤ T) :
    -Δ*T+D*√T ≤ D^2/(4*Δ) := by
  apply (le_div_iff₀ (mul_pos (by norm_num) hΔ)).mpr
  have ht := congrArg (fun x : ℝ => 4*Δ^2*x) (sq_sqrt hT)
  nlinarith only [sq_nonneg (2*Δ*√T-D), ht]

/-- Combine the diagonal deficit and the two off-diagonal bounds in F.1. -/
theorem projected_compare_kernel {θ ψ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {x H s : Ω → ℝ} {c T W b₀ b₁ mV Iplus : ℝ}
    (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (hx : MemLp x 2 P) (hH : MemLp H 2 P)
    (hT : 0 ≤ T) (hmV : 0 ≤ mV) (hI : 0 ≤ Iplus) (hΔ : 0 < c-32/27*W)
    (hdiag : (∫ w, projectedKernel θ ψ (x w) ∂P) ≤
      (∫ w, projectedKernel θ ψ (s w) ∂P)-c*T)
    (hsecond : (∫ w, H w^2 ∂P) ≤ W*T)
    (hlinear : -(∫ w, H w * projectedKernelSlope θ ψ (x w) ∂P) ≤
      b₀*√mV+b₁*√(mV*Iplus*T)) :
    (∫ w, projectedKernel θ ψ (x w-H w) ∂P) ≤
      (∫ w, projectedKernel θ ψ (s w) ∂P)+b₀*√mV+
        b₁^2*mV*Iplus/(4*(c-32/27*W)) := by
  have hshift := projected_kernel_expected_shift hθ hψ hx hH
  have hcost := mul_le_mul_of_nonneg_left hsecond (by norm_num : 0 ≤ (32:ℝ)/27)
  have hmax := projected_square_completion (b₁*√(mV*Iplus)) hΔ hT
  rw [mul_pow, sq_sqrt (mul_nonneg hmV hI)] at hmax
  rw [sqrt_mul (mul_nonneg hmV hI), ← mul_assoc] at hlinear
  calc
    _ ≤ (∫ w, projectedKernel θ ψ (s w) ∂P)+b₀*√mV+
        (-(c-32/27*W)*T+(b₁*√(mV*Iplus))*√T) := by
      linarith only [hshift, hcost, hdiag, hlinear]
    _ ≤ _ := add_le_add le_rfl (by simpa only [mul_assoc] using hmax)

end
end V8.RealModel
