import V8Math.ProjectedTangent
import Mathlib.MeasureTheory.Function.L2Space

open Real MeasureTheory
open scoped Real
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

variable {θ ψ : ℝ}

private theorem projected_kernel_growth (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (u : ℝ) :
    0 ≤ projectedKernel θ ψ u ∧ projectedKernel θ ψ u ≤ (32/27)*u^2 := by
  have hk0 : projectedKernel θ ψ 0 = 0 := by simp [projectedKernel]
  have hs0 : projectedKernelSlope θ ψ 0 = 0 := by simp [projectedKernelSlope]
  simpa only [hk0, hs0, sub_zero, mul_zero, add_zero, zero_add] using projected_kernel_tangent_gap hθ hψ 0 u

theorem projected_kernel_slope_growth (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (u : ℝ) :
    |projectedKernelSlope θ ψ u| ≤ (64/27)*|u| := by
  unfold projectedKernelSlope
  have h : ‖∫ z in (0:ℝ)..u, projectedCurvature θ ψ z‖ ≤ (64/27)*|u-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => by
      rw [norm_of_nonneg (projected_curvature_pos θ ψ z).le]
      exact projected_curvature_le hθ hψ z
  rw [Real.norm_eq_abs, sub_zero] at h
  exact h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {x y : Ω → ℝ}

theorem projected_kernel_integrable (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (hx : MemLp x 2 P) :
    Integrable (fun w => projectedKernel θ ψ (x w)) P := by
  have hc : Continuous (projectedKernel θ ψ) :=
    continuous_iff_continuousAt.mpr fun u => (projected_kernel_deriv θ ψ u).continuousAt
  refine (hx.integrable_sq.const_mul (32/27)).mono'
    (hc.measurable.comp_aemeasurable hx.aemeasurable).aestronglyMeasurable ?_
  exact ae_of_all P fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (projected_kernel_growth hθ hψ (x w)).1]
    exact (projected_kernel_growth hθ hψ (x w)).2

theorem projected_kernel_slope_lp (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (hx : MemLp x 2 P) :
    MemLp (fun w => projectedKernelSlope θ ψ (x w)) 2 P := by
  have hc : Continuous (projectedKernelSlope θ ψ) :=
    continuous_iff_continuousAt.mpr fun u => (projected_kernel_slope_deriv θ ψ u).continuousAt
  refine (hx.norm.const_mul (64/27)).mono'
    (hc.measurable.comp_aemeasurable hx.aemeasurable).aestronglyMeasurable ?_
  exact ae_of_all P fun w => by
    simpa only [Real.norm_eq_abs] using projected_kernel_slope_growth hθ hψ (x w)

/-- Expected second-order bound used to separate the off-diagonal part from \(K(L+y_\theta)\). -/
theorem projected_kernel_expected_shift (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0)
    (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    (∫ w, projectedKernel θ ψ (x w-y w) ∂P) ≤
      (∫ w, projectedKernel θ ψ (x w) ∂P) -
      (∫ w, y w * projectedKernelSlope θ ψ (x w) ∂P) + (32/27) * (∫ w, y w^2 ∂P) := by
  have hi := projected_kernel_integrable hθ hψ (hx.sub hy)
  have hk := projected_kernel_integrable hθ hψ hx
  have hs : Integrable (fun w => y w * projectedKernelSlope θ ψ (x w)) P :=
    hy.integrable_mul (projected_kernel_slope_lp hθ hψ hx)
  have hq := hy.integrable_sq.const_mul (32/27)
  have hsub : Integrable
      (fun w => projectedKernel θ ψ (x w) - y w * projectedKernelSlope θ ψ (x w)) P := hk.sub hs
  rw [← integral_const_mul, ← integral_sub hk hs, ← integral_add hsub hq]
  refine integral_mono hi (hsub.add hq) fun w => ?_
  have ht := (projected_kernel_tangent_gap hθ hψ (x w) (x w-y w)).2
  change _ ≤ projectedKernel θ ψ (x w) - y w * projectedKernelSlope θ ψ (x w) + (32/27)*y w^2
  nlinarith only [ht]

end
end V8.RealModel
