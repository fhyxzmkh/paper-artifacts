import V8Math.MillKernel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t d : ℝ}

theorem millKappa_density (ht : |t| ≤ 0.012) (d x : ℝ) :
    millKappa t d x * rampPDF t d x = millFlux t d x :=
  div_mul_cancel₀ _ (rampPDF_pos ht _ _).ne'

theorem millKappa_zero (d : ℝ) : millKappa 0 d = fun _ => 1 := by
  ext x
  rw [millKappa,millFlux,millSignal_zero,standard_upper_first,rampPDF,rampWeight]
  simp [div_self (phi_pos x).ne']

theorem mill_stein_parts (ht : |t| ≤ 0.012) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hi : Integrable (fun x => x*g x) (millSignal t d))
    (hj : Integrable (fun x => millKappa t d x*g' x) (millSignal t d))
    (hk : Integrable (fun x => g x*millKappa t d x) (millSignal t d)) :
    (∫ x, x*g x ∂millSignal t d) = ∫ x, millKappa t d x*g' x ∂millSignal t d := by
  have hu : Integrable (fun x => g x*millFlux t d x) := by
    have h := (mill_signal_integrable ht).mp hk
    simp_rw [mul_assoc,millKappa_density ht] at h
    exact h
  let D := fun x => (millKappa t d x*g' x - x*g x)*rampPDF t d x
  have hh : Integrable D := (mill_signal_integrable ht).mp (hj.sub hi)
  have he (x : ℝ) : HasDerivAt (fun y => g y*millFlux t d y) (D x) x := by
    convert (hg x).mul (millFlux_derivative ht d x) using 1
    unfold D
    rw [← millKappa_density ht]
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable he hh hu
  apply Eq.symm
  rw [← sub_eq_zero,← integral_sub hj hi,mill_signal_integral ht]
  exact hz

theorem millKappa_mean (ht : |t| ≤ 0.012) (hd : 0 < d) :
    (∫ x, millKappa t d x ∂millSignal t d) = 1-(t*millBeta d)^2 := by
  let _ := (mill_signed_band ht d).1
  have hl := mill_signed_lp ht d
  have hm := (millKappa_cont ht d).measurable
  have hb := millKappa_uniform ht hd
  have hi : Integrable (fun x => x*x) (millSignal t d) := hl.integrable_mul hl
  have hj : Integrable (fun x => millKappa t d x*1) (millSignal t d) := by
    simpa only [mul_one] using (hb.integrable hm (μ := millSignal t d))
  have h := mill_stein_parts ht (fun x => hasDerivAt_id' x) hi hj
    (hb.mul_integrable hm (hl.integrable (by norm_num)))
  simp only [← sq, mul_one] at h
  rw [← h,mill_signed_second ht]

end
end V8.RealModel
