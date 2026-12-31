import V8Math.MillMirror

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t d : ℝ}
theorem rampPDF_neg (t d x : ℝ) : rampPDF (-t) d (-x) = rampPDF t d x := by
  rw [rampPDF,rampPDF,neg_mul,show -x- -(t*millBeta d) = -(x-t*millBeta d) by ring,
    rampWeight,rampWeight,millRamp_odd,neg_mul_neg,phi_eq,phi_eq,neg_sq]

theorem millKappa_neg (ht : |t| ≤ 0.012) (d x : ℝ) :
    millKappa (-t) d (-x) = millKappa t d x := by
  rw [millKappa,millFlux_neg ht,rampPDF_neg,millKappa]

theorem millKappa_bound (ht : |t| ≤ 0.012) (hd : 0 < d) (x : ℝ) :
    |millKappa t d x-1| ≤ 1.025*0.012 := by
  rcases le_total (t*millBeta d) x with h|h
  · simpa only [sub_add_cancel] using millKappa_right ht hd (sub_nonneg.mpr h)
  have h' : 0 ≤ -x-(-t)*millBeta d := by linarith
  have hi := millKappa_right (show |(-t)| ≤ 0.012 by rwa [abs_neg]) hd h'
  rwa [sub_add_cancel,millKappa_neg ht] at hi

theorem millKappa_uniform (ht : |t| ≤ 0.012) (hd : 0 < d) :
    UniformBound (millKappa t d) := by
  refine ⟨2,by norm_num,fun x => ?_⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (millKappa_bound ht hd x)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem millFlux_eq (ht : |t| ≤ 0.012) (d x : ℝ) :
    millFlux t d x = ∫ z in Ioi x, z*rampPDF t d z := by
  rw [millFlux,← integral_indicator measurableSet_Ioi,mill_signal_integral ht,
    ← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (ae_of_all _ fun y => by by_cases h : x < y <;> simp [h])

theorem millFlux_derivative (ht : |t| ≤ 0.012) (d x : ℝ) :
    HasDerivAt (millFlux t d) (-(x*rampPDF t d x)) x := by
  let _ := (mill_signed_band ht d).1
  let f := fun z => z*rampPDF t d z
  have hf : Continuous f := continuous_id'.mul (rampPDF_cont _ _)
  have hi : Integrable f := (mill_signal_integrable ht).mp
    ((mill_signed_lp ht d).integrable (by norm_num))
  have he : millFlux t d = fun y => millFlux t d 0 - ∫ z in (0:ℝ)..y, f z := by
    funext y
    rw [millFlux_eq ht,millFlux_eq ht]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn)
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter (hf.continuousAt (x:=x))
  rw [he]
  exact h.const_sub _

theorem millKappa_cont (ht : |t| ≤ 0.012) (d : ℝ) : Continuous (millKappa t d) :=
  (continuous_iff_continuousAt.mpr fun x => (millFlux_derivative ht d x).continuousAt).div
    (rampPDF_cont _ _) (fun x => (rampPDF_pos ht d x).ne')

end
end V8.RealModel
