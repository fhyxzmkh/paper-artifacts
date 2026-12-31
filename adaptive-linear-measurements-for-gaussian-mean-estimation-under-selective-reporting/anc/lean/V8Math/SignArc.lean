import V8Math.SignFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {r : ℝ}

theorem corr_arc {a : ℝ} (ha : a ∈ Icc (0:ℝ) 0.8) :
    (∫ t in (0:ℝ)..a, corrDensity 0 1 t) = Real.arcsin a := by
  have hm : uIcc 0 a ⊆ Icc (0:ℝ) 0.8 := by
    rw [uIcc_of_le ha.1]; exact Icc_subset_Icc_right ha.2
  have hd (t : ℝ) (ht : t ∈ uIcc 0 a) : HasDerivAt Real.arcsin (corrDensity 0 1 t) t := by
    obtain ⟨h0,h1⟩ := hm ht
    simpa [corrDensity,corrSd] using Real.hasDerivAt_arcsin
      (show t ≠ -1 by linarith) (show t ≠ 1 by linarith)
  have hc : IntervalIntegrable (corrDensity 0 1) volume 0 a := ((corrDensity_cont 0 (b := 1) abs_one).mono hm).intervalIntegrable
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc

theorem smoothSign_arc (hr : |r| < 0.8) :
    (∫ x, smoothSign 0 r x ^ 2 ∂standardG) = (2/π)*Real.arcsin (r^2) := by
  have hr' : r^2 ∈ Icc (0:ℝ) 0.8 := ⟨sq_nonneg _,by nlinarith [sq_abs r,abs_nonneg r]⟩
  rw [smoothSign_square 0 hr,corr_arc hr',oddGaussianTail_zero]
  ring

theorem smoothSign_average (hr : |r| ≤ 0.8) :
    smoothSign 0 r = gaussianAverage r (corrSd r) signStep := by
  funext x
  rw [gaussianAverage,shifted_sign_expectation _ (corrSd_pos hr),smoothSign,corrArg,zero_add]

theorem smoothSign_first (hr : |r| ≤ 0.8) :
    (∫ x, x*smoothSign 0 r x ∂standardG) = r*capBiasUnit := by
  have hs : r^2+corrSd r^2 = 1 := by rw [corrSd_sq hr];ring
  have h := normalCoeff_one (gaussianAverage_lp hs signStep_lp)
  simp only [gaussianAverage_coeff hs signStep_lp,normalCoeff_one signStep_lp,
    signStep_first,pow_one] at h
  rw [smoothSign_average hr]
  exact h.symm

theorem smoothSign_residual (hr : |r| < 0.8) :
    (∫ x, (capBiasUnit*r*x - smoothSign 0 r x)^2 ∂standardG) =
      (2/π)*(Real.arcsin (r^2)-r^2) := by
  have hs : r^2+corrSd r^2 = 1 := by rw [corrSd_sq hr.le];ring
  have ht : MemLp (smoothSign 0 r) 2 standardG := by
    rw [smoothSign_average hr.le]; exact gaussianAverage_lp hs signStep_lp
  have e (x : ℝ) : (capBiasUnit*r*x - smoothSign 0 r x)^2 =
      (capBiasUnit*r)^2*x^2 + smoothSign 0 r x ^ 2 - 2*(capBiasUnit*r)*(x*smoothSign 0 r x) := by
    ring
  have hi := standardG_memLp.integrable_sq.const_mul ((capBiasUnit*r)^2)
  have hj := ht.integrable_sq
  have hk : Integrable (fun x => x*smoothSign 0 r x) standardG := standardG_memLp.integrable_mul ht
  have h2 : Integrable (fun x => (capBiasUnit*r)^2*x^2 + smoothSign 0 r x ^ 2) standardG := hi.add hj
  simp_rw [e]
  rw [integral_sub h2 (hk.const_mul _),integral_add hi hj,
    integral_const_mul,integral_const_mul,standardG_second,smoothSign_arc hr,smoothSign_first hr.le]
  have hb : capBiasUnit ^ 2 = 2/π := Real.sq_sqrt (by positivity)
  linear_combination (-r^2)*hb

end
end V8.RealModel
