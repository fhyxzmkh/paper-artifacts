import V8Math.ProjectedKernel
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

private theorem projected_curvature_continuous (θ ψ : ℝ) : Continuous (projectedCurvature θ ψ) :=
  continuous_iff_continuousAt.mpr fun u => (projected_curvature_deriv θ ψ u).continuousAt

/-- The first derivative of the kernel \(K_\theta\) in the binary gain formula. -/
def projectedKernelSlope (θ ψ u : ℝ) :=
  ∫ z in (0:ℝ)..u, projectedCurvature θ ψ z

/-- The kernel \(K_\theta\) in the binary gain formula. -/
def projectedKernel (θ ψ u : ℝ) :=
  u * projectedKernelSlope θ ψ u - ∫ z in (0:ℝ)..u, z * projectedCurvature θ ψ z

theorem projected_kernel_eq (θ ψ u : ℝ) :
    projectedKernel θ ψ u = ∫ z in (0:ℝ)..u, (u-z) * projectedCurvature θ ψ z := by
  have hc := projected_curvature_continuous θ ψ
  have hu : IntervalIntegrable (fun z : ℝ => u * projectedCurvature θ ψ z) volume 0 u :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hz : IntervalIntegrable (fun z : ℝ => z * projectedCurvature θ ψ z) volume 0 u :=
    (continuous_id'.mul hc).intervalIntegrable _ _
  rw [projectedKernel, projectedKernelSlope, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hu hz]
  congr 1
  funext z
  ring

theorem projected_kernel_slope_deriv (θ ψ u : ℝ) :
    HasDerivAt (projectedKernelSlope θ ψ) (projectedCurvature θ ψ u) u := by
  have hc := projected_curvature_continuous θ ψ
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem projected_kernel_deriv (θ ψ u : ℝ) :
    HasDerivAt (projectedKernel θ ψ) (projectedKernelSlope θ ψ u) u := by
  have hc := continuous_id'.mul (projected_curvature_continuous θ ψ)
  have hj := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter (hc.continuousAt (x := u))
  convert (((hasDerivAt_id u).mul (projected_kernel_slope_deriv θ ψ u)).sub hj) using 1
  · rfl
  · simp only [one_mul, Pi.mul_apply, id_eq, add_sub_cancel_right]

private theorem tangent_le_of_nonneg_second {f g k : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (k x) x)
    (hk : ∀ x, 0 ≤ k x) (z u : ℝ) : f z + (u-z)*g z ≤ f u := by
  have hcont := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hc : ConvexOn ℝ (univ : Set ℝ) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (f' := g) (f'' := k) convex_univ hcont.continuousOn
      (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => (hg x).hasDerivWithinAt) (fun x _ => hk x)
  rcases lt_trichotomy z u with hzu | rfl | huz
  · have hs := hc.deriv_le_slope (mem_univ z) (mem_univ u) hzu (hf z).differentiableAt
    rw [(hf z).deriv, slope_def_field] at hs
    have ht := (le_div_iff₀ (sub_pos.mpr hzu)).mp hs
    nlinarith only [ht]
  · simp
  · have hs := hc.slope_le_deriv (mem_univ u) (mem_univ z) huz (hf z).differentiableAt
    rw [(hf z).deriv, slope_def_field] at hs
    have ht := (div_le_iff₀ (sub_pos.mpr huz)).mp hs
    nlinarith only [ht]

/-- The tangent is a lower bound, with remainder at most \(32/27\) times the squared error. -/
theorem projected_kernel_tangent_gap {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (z u : ℝ) :
    projectedKernel θ ψ z + (u-z)*projectedKernelSlope θ ψ z ≤ projectedKernel θ ψ u ∧
    projectedKernel θ ψ u ≤
      projectedKernel θ ψ z + (u-z)*projectedKernelSlope θ ψ z + (32/27)*(u-z)^2 := by
  refine ⟨tangent_le_of_nonneg_second (projected_kernel_deriv θ ψ)
    (projected_kernel_slope_deriv θ ψ) (fun x => (projected_curvature_pos θ ψ x).le) z u, ?_⟩
  have hf (x : ℝ) :
      HasDerivAt (fun t => (32/27) * t^2 - projectedKernel θ ψ t)
        ((32/27) * (2*x) - projectedKernelSlope θ ψ x) x := by
    have hp : HasDerivAt (fun t : ℝ => (32/27) * t^2) ((32/27) * (2*x)) x := by
      simpa only [Pi.pow_apply, id_eq, pow_one, Nat.reduceSub, Nat.cast_ofNat, mul_one]
        using ((hasDerivAt_id x).pow 2).const_mul (32/27)
    exact hp.sub (projected_kernel_deriv θ ψ x)
  have hg (x : ℝ) :
      HasDerivAt (fun t => (32/27) * (2*t) - projectedKernelSlope θ ψ t)
        ((32/27) * 2 - projectedCurvature θ ψ x) x := by
    have hp : HasDerivAt (fun t : ℝ => (32/27) * (2*t)) ((32/27) * 2) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul 2).const_mul (32/27)
    exact hp.sub (projected_kernel_slope_deriv θ ψ x)
  have ht := tangent_le_of_nonneg_second hf hg (fun x => by
    linarith only [projected_curvature_le hθ hψ x]) z u
  nlinarith only [ht]

end
end V8.RealModel
