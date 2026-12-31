import V8Math.ProjectedGainCoordinates
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Real MeasureTheory Set Filter
open scoped Real Topology Interval
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

private theorem projected_kernel_slope_expand (a p y z : ℝ) :
    (∫ x in (0:ℝ)..z, (y-x) * projectedCurvature a p x) =
      projectedKernel a p z + (y-z) * projectedKernelSlope a p z := by
  have hcurv : Continuous (projectedCurvature a p) :=
    continuous_iff_continuousAt.mpr fun u => (projected_curvature_deriv a p u).continuousAt
  have h₁ : IntervalIntegrable (fun x => y * projectedCurvature a p x) volume 0 z :=
    (continuous_const.mul hcurv).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x => x * projectedCurvature a p x) volume 0 z :=
    (continuous_id'.mul hcurv).intervalIntegrable _ _
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    projectedKernel, projectedKernelSlope]
  ring

private theorem projected_interval_parameter_deriv {F G : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hderiv : ∀ b x, HasDerivAt (fun t => F t x) (G b x) b) (a z : ℝ) :
    HasDerivAt (fun b => ∫ x in (0:ℝ)..z, F b x) (∫ x in (0:ℝ)..z, G a x) a := by
  let s := Icc (a-1) (a+1)
  have hs : s ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hc : IsCompact (s ×ˢ uIcc (0:ℝ) z) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C,hC⟩ := hc.bddAbove_image hG.norm.continuousOn
  have hF1 (b : ℝ) : Continuous (F b) := hF.comp (continuous_const.prodMk continuous_id)
  have hG1 (b : ℝ) : Continuous (G b) := hG.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := volume) (a := 0) (b := z) (bound := fun _ => C)
    hs (Eventually.of_forall fun b => (hF1 b).aestronglyMeasurable)
    ((hF1 a).intervalIntegrable _ _) (hG1 a).aestronglyMeasurable ?_
    intervalIntegrable_const (ae_of_all _ fun x _ b _ => hderiv b x)).2
  apply ae_of_all
  intro x hx b hb
  exact hC ⟨(b,x),⟨hb,uIoc_subset_uIcc hx⟩,rfl⟩

/-- Derivative in the density-path parameter at a fixed finite log odds. -/
theorem projected_kernel_slope_parameter_deriv {ψ y : ℝ → ℝ} (hy : Continuous y)
    (hψ : ∀ a, HasDerivAt ψ (y a) a) (a z : ℝ) :
    HasDerivAt (fun b => projectedKernelSlope b (ψ b) z)
      (projectedKernel a (ψ a) z + (y a-z)*projectedKernelSlope a (ψ a) z) a := by
  let F (b x : ℝ) := projectedCurvature b (ψ b) x
  let G (b x : ℝ) := (y b-x) * F b x
  have hp : Continuous ψ := continuous_iff_continuousAt.mpr fun b => (hψ b).continuousAt
  have hF : Continuous (Function.uncurry F) := by
    have he : Continuous (fun v : ℝ × ℝ => ψ v.1 - v.1*v.2) :=
      (hp.comp continuous_fst).sub (continuous_fst.mul continuous_snd)
    change Continuous (fun v : ℝ × ℝ => 2 * exp (ψ v.1-v.1*v.2) / cosh v.2^3)
    exact (continuous_const.mul (Real.continuous_exp.comp he)).div
      ((Real.continuous_cosh.comp continuous_snd).pow 3) (fun v => (pow_pos (cosh_pos v.2) _).ne')
  have hG : Continuous (Function.uncurry G) :=
    ((hy.comp continuous_fst).sub continuous_snd).mul hF
  have hderiv (b x : ℝ) : HasDerivAt (fun t => F t x) (G b x) b := by
    have hx : HasDerivAt (fun t : ℝ => t*x) x b := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id b).mul_const x
    have harg : HasDerivAt (fun t : ℝ => ψ t-t*x) (y b-x) b := (hψ b).sub hx
    unfold G F projectedCurvature
    have hv : (y b-x)*(2*exp (ψ b-b*x)/cosh x^3) =
        2*(exp (ψ b-b*x)*(y b-x))/cosh x^3 := by ring
    rw [hv]
    exact (harg.exp.const_mul 2).div_const _
  have hh := projected_interval_parameter_deriv hF hG hderiv a z
  change HasDerivAt (fun b => projectedKernelSlope b (ψ b) z)
    (∫ x in (0:ℝ)..z, (y a-x) * projectedCurvature a (ψ a) x) a at hh
  rw [projected_kernel_slope_expand] at hh
  exact hh

/-- Derivative of the interior posterior action function along the density path. -/
theorem projected_gain_parameter_deriv {ψ y : ℝ → ℝ} (hy : Continuous y)
    (hψ : ∀ a, HasDerivAt ψ (y a) a) (a : ℝ) {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun b => projectedGain b (ψ b) w)
      (projectedKernel a (ψ a) (artanh w) +
        (y a-artanh w)*projectedKernelSlope a (ψ a) (artanh w)) a := by
  have h : (fun b => projectedGain b (ψ b) w) =
      fun b => projectedKernelSlope b (ψ b) (artanh w) :=
    funext fun b => projected_gain_to_kernel_slope b (ψ b) hw
  rw [h]
  exact projected_kernel_slope_parameter_deriv hy hψ a (artanh w)

end
end V8.RealModel
