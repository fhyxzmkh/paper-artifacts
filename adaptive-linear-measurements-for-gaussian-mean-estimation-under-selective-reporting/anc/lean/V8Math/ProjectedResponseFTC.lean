import V8Math.ProjectedResponse
import V8Math.ProjectedShift
import V8Math.ProxyAverage
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real MeasureTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel
noncomputable section

theorem projected_response_continuous {θ ψ : ℝ} {P : Measure ℝ} {ρ s : ℝ → ℝ}
    (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (mρ : Measurable ρ) (ms : Measurable s)
    (hi : Integrable (fun x => ρ x*s x) P) :
    Continuous (Function.uncurry (projectedResponse θ ψ P ρ s)) := by
  let F (p : ℝ × ℝ) (u : ℝ) := ρ u*s u*projectedCurvature θ ψ (p.2+p.1*s u)
  have hcurv : Continuous (projectedCurvature θ ψ) :=
    continuous_iff_continuousAt.mpr fun t => (projected_curvature_deriv θ ψ t).continuousAt
  have hm (p : ℝ × ℝ) : Measurable (F p) :=
    (mρ.mul ms).mul (hcurv.measurable.comp ((ms.const_mul p.1).const_add p.2))
  have hc (u : ℝ) : Continuous (fun p => F p u) :=
    (hcurv.comp (continuous_snd.add (continuous_fst.mul continuous_const))).const_mul (ρ u*s u)
  refine continuous_of_dominated (F := F) (fun p => (hm p).aestronglyMeasurable)
    (fun p => ae_of_all _ fun u => ?_) (hi.abs.const_mul (64/27)) (ae_of_all _ hc)
  change ‖ρ u*s u*projectedCurvature θ ψ (p.2+p.1*s u)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (projected_curvature_pos θ ψ _),mul_comm (64/27)]
  exact mul_le_mul_of_nonneg_left (projected_curvature_le hθ hψ _) (abs_nonneg _)

/-- Conditional integration of one report gives the precise response integral in F.1. -/
theorem projected_response_integral {θ ψ : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {ρ s : ℝ → ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0)
    (hρ : CenterTerm P ρ) (hs : CenterTerm P s) (p z : ℝ) :
    (∫ x, ρ x*projectedKernelSlope θ ψ (z+p*s x) ∂P) =
      ∫ t in (0:ℝ)..p, projectedResponse θ ψ P ρ s t z := by
  let f (t x : ℝ) := ρ x*projectedKernelSlope θ ψ (z+t*s x)
  let g (t x : ℝ) := ρ x*s x*projectedCurvature θ ψ (z+t*s x)
  have hcurv : Continuous (projectedCurvature θ ψ) :=
    continuous_iff_continuousAt.mpr fun t => (projected_curvature_deriv θ ψ t).continuousAt
  have fi (t : ℝ) : Integrable (f t) P :=
    hρ.lp.integrable_mul (projected_kernel_slope_lp hθ hψ ((memLp_const z).add (hs.lp.const_mul t)))
  have hi : Integrable (fun x => ρ x*s x) P := hρ.lp.integrable_mul hs.lp
  have hb (t x : ℝ) : ‖g t x‖ ≤ (64/27)*|ρ x*s x| := by
    change ‖ρ x*s x*projectedCurvature θ ψ (z+t*s x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (projected_curvature_pos θ ψ _),mul_comm (64/27)]
    exact mul_le_mul_of_nonneg_left (projected_curvature_le hθ hψ _) (abs_nonneg _)
  have hd (t x : ℝ) : HasDerivAt (fun u => f u x) (g t x) t := by
    have ht : HasDerivAt (fun u : ℝ => z+u*s x) (s x) t := by
      simpa only [id,one_mul] using ((hasDerivAt_id t).mul_const (s x)).const_add z
    have h := ((projected_kernel_slope_deriv θ ψ (z+t*s x)).comp t ht).const_mul (ρ x)
    convert h using 1
    · rfl
    · unfold g
      ring
  have mg : Measurable (Function.uncurry g) := by
    change Measurable (fun v : ℝ × ℝ => (ρ v.2*s v.2)*projectedCurvature θ ψ (z+v.1*s v.2))
    have harg : Measurable (fun v : ℝ × ℝ => z+v.1*s v.2) :=
      (measurable_fst.mul (hs.meas.comp measurable_snd)).const_add z
    exact ((hρ.meas.mul hs.meas).comp measurable_snd).mul (hcurv.measurable.comp harg)
  have hprod : Integrable (Function.uncurry g) ((volume.restrict (uIoc (0:ℝ) p)).prod P) := by
    let _ : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) p)) := by
      rcases le_total (0:ℝ) p with h | h
      · rw [uIoc_of_le h]
        infer_instance
      · rw [uIoc_of_ge h]
        infer_instance
    have d : Integrable (fun x => (64/27)*|ρ x*s x|) P := hi.abs.const_mul (64/27)
    exact (d.comp_snd (volume.restrict (uIoc (0:ℝ) p))).mono' mg.aestronglyMeasurable
      (ae_of_all _ fun v => hb v.1 v.2)
  have hpoint (x : ℝ) : (∫ t in (0:ℝ)..p, g t x) = f p x-f 0 x := by
    have hcx : Continuous (fun t : ℝ => g t x) :=
      (hcurv.comp ((continuous_id.mul continuous_const).const_add z)).const_mul (ρ x*s x)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t x) (hcx.intervalIntegrable 0 p)
  have hzero : (∫ x, f 0 x ∂P) = 0 := by
    simp only [f,zero_mul,add_zero,integral_mul_const,hρ.zero,zero_mul]
  calc
    (∫ x, ρ x*projectedKernelSlope θ ψ (z+p*s x) ∂P) = ∫ x, f p x ∂P := rfl
    _ = (∫ x, f p x ∂P)-(∫ x, f 0 x ∂P) := by rw [hzero,sub_zero]
    _ = ∫ x, f p x-f 0 x ∂P := (integral_sub (fi p) (fi 0)).symm
    _ = ∫ x, (∫ t in (0:ℝ)..p, g t x) ∂P := integral_congr_ae (ae_of_all _ fun x => (hpoint x).symm)
    _ = ∫ t in (0:ℝ)..p, (∫ x, g t x ∂P) := (intervalIntegral_integral_swap hprod).symm
    _ = _ := rfl

end
end V8.RealModel
