import Transport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Real Filter Topology

namespace Polar
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A quantile coupling can live on the product of the matrix draw and
a uniform quantile. The hypotheses are pointwise convergence off a null
set and a uniform second moment, not convergence of Wasserstein costs. -/
theorem quantile_l1 (q : ℕ → Ω → ℝ) (r : Ω → ℝ)
    (iq : ∀ n, Integrable (q n) μ) (ir : Integrable r μ)
    (isq : ∀ n, Integrable (fun w => (q n w)^2) μ)
    (isr : Integrable (fun w => (r w)^2) μ)
    {K : ℝ} (hk : 0 < K)
    (bound : ∀ n, (∫ w, (q n w)^2 ∂μ) + (∫ w, (r w)^2 ∂μ) ≤ K)
    (conv : ∀ᵐ w ∂μ, Tendsto (fun n => q n w) atTop (𝓝 (r w))) :
    Tendsto (fun n => ∫ w, |q n w-r w| ∂μ) atTop (𝓝 0) := by
  let d := fun n w => |q n w-r w|
  have idist (n) : Integrable (d n) μ := ((iq n).sub ir).abs
  have clip (R : ℝ) (hr : 0 < R) :
      Tendsto (fun n => ∫ w, min (d n w) R ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (μ:=μ) (F:=fun n w => min (d n w) R) (f:=fun _ => (0:ℝ)) (fun _ => R)
      (fun n => ((idist n).inf (integrable_const R)).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · simpa using h
    · filter_upwards with w
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (abs_nonneg _) hr.le)]
      exact min_le_right _ _
    · filter_upwards [conv] with w hw
      simpa [d,min_eq_left hr.le] using ((hw.sub (tendsto_const_nhds (x:=r w))).abs.min
        (tendsto_const_nhds (x:=R)))
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb => ?_⟩
  · exact Eventually.of_forall fun n => hb.trans_le (integral_nonneg fun _ => abs_nonneg _)
  let R := 4*K/b
  have hr : 0 < R := by unfold R;positivity
  have heq : (2/R)*K = b/2 := by unfold R; field_simp; norm_num
  filter_upwards [(clip R hr).eventually (gt_mem_nhds (by linarith : 0 < b/2))] with n hn
  have iu : Integrable (fun w => min (d n w) R) μ := (idist n).inf (integrable_const R)
  have hv := ((isq n).add isr).const_mul (2/R)
  have hle : (∫ w, d n w ∂μ) ≤
      ∫ w, min (d n w) R + 2/R * ((q n w)^2 + (r w)^2) ∂μ := by
    apply integral_mono (idist n) (iu.add hv)
    intro w
    change d n w ≤ min (d n w) R + 2/R * ((q n w)^2 + (r w)^2)
    rcases le_total (d n w) R with hs|hs
    · rw [min_eq_left hs]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hs]
      have a : (d n w)^2 ≤ 2*((q n w)^2+(r w)^2) := by
        unfold d
        rw [sq_abs]
        nlinarith [sq_nonneg (q n w + r w)]
      field_simp
      nlinarith only [a,hs,hr]
  have hv' : Integrable (fun w => 2/R*((q n w)^2+(r w)^2)) μ := hv
  rw [integral_add iu hv',integral_const_mul,integral_add (isq n) isr] at hle
  change (∫ w, min (d n w) R ∂μ) < b/2 at hn
  change (∫ w, d n w ∂μ) < b
  linarith only [hle,hn,heq,mul_le_mul_of_nonneg_left (bound n) (show 0 ≤ 2/R by positivity)]

end
end Polar

#print axioms Polar.quantile_l1
