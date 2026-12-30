import Paper.GaussianCapacityCertificate
import Paper.GaussianTailHermite

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace Paper

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped Polynomial

noncomputable def gaussianFirstResidual (R c : ℝ) : ℝ :=
  (R-1)*(standardGaussianDensity c-c*gaussianSurvival c)-c

theorem gaussianShiftPolynomialFunctional_hermite (m : ℝ) (j : ℕ) :
    gaussianShiftPolynomialFunctional m (realHermitePolynomial j) = m^j := by
  rw [gaussianShiftPolynomialFunctional_apply]
  simp only [← hermiteEval_eq_realHermitePolynomial,integral_hermiteEval_gaussian_shift]

theorem gaussianShiftPolynomialFunctional_line (m c : ℝ) :
    gaussianShiftPolynomialFunctional m (X-C c) = m-c := by
  rw [map_sub,← realHermitePolynomial_one,
    show C c = c • realHermitePolynomial 0 by simp [realHermitePolynomial_zero,Polynomial.smul_eq_C_mul],
    map_smul,gaussianShiftPolynomialFunctional_hermite,gaussianShiftPolynomialFunctional_hermite]
  simp

theorem integral_gaussianThresholdWeight_line (R c : ℝ) (p : ℝ[X]) :
    (∫ x, p.eval x*gaussianThresholdWeight R (X-C c) x ∂standardGaussian) =
      (∫ x, p.eval x ∂standardGaussian)+(R-1)*(∫ x in Ioi c, p.eval x ∂standardGaussian) := by
  classical
  have he : (fun x => p.eval x*gaussianThresholdWeight R (X-C c) x) =
      fun x => p.eval x+(R-1)*(Ioi c).indicator (fun x => p.eval x) x := by
    funext x
    simp only [gaussianThresholdWeight,eval_sub,eval_X,eval_C,sub_pos]
    by_cases hx : c < x
    · rw [ite_eq_left hx,Set.indicator_of_mem (show x ∈ Ioi c from hx)]
      ring
    · rw [ite_eq_right hx,Set.indicator_of_notMem (show x ∉ Ioi c from hx),mul_one,mul_zero,add_zero]
  have h := polynomialEval_integrable_gaussian p 0 1
  rw [he,integral_add h ((h.indicator measurableSet_Ioi).const_mul _),
    integral_const_mul,integral_indicator measurableSet_Ioi]

theorem gaussianThresholdWeight_line_mass (R c : ℝ) :
    (∫ x, gaussianThresholdWeight R (X-C c) x ∂standardGaussian) =
      1+(R-1)*gaussianSurvival c := by
  simpa only [eval_one,one_mul,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul,
    gaussianSurvival] using integral_gaussianThresholdWeight_line R c 1

theorem gaussianThresholdWeight_line_firstMoment (R c : ℝ) :
    (∫ x, (realHermitePolynomial 1).eval x*gaussianThresholdWeight R (X-C c) x ∂standardGaussian) =
      (R-1)*standardGaussianDensity c := by
  rw [integral_gaussianThresholdWeight_line,
    ← gaussianShiftPolynomialFunctional_apply 0,
    gaussianShiftPolynomialFunctional_hermite,zero_pow (by decide : (1 : ℕ) ≠ 0),
    zero_add,integral_realHermitePolynomial_succ_Ioi 0,
    realHermitePolynomial_zero,eval_one,mul_one]

/-- The one-dimensional threshold equation certifies the exact first-order
capacity. -/
theorem gaussianMomentCapacity_one_of_root {R c : ℝ} (hR : 1 < R) (hc : 0 ≤ c)
    (hRoot : gaussianFirstResidual R c = 0) :
    gaussianMomentCapacity 1 R = c := by
  let A : ℝ[X] := X-C c
  apply gaussianMomentCapacity_eq_of_threshold_certificate (by decide : 0 < 1) hR hc A
  · exact (natDegree_sub_le _ _).trans (by simp)
  · intro j
    have hj : j.val = 0 := by omega
    rw [hj,zero_add,pow_one]
    change (∫ x, (realHermitePolynomial 1).eval x*gaussianThresholdWeight R (X-C c) x ∂standardGaussian) /
      (∫ x, gaussianThresholdWeight R (X-C c) x ∂standardGaussian) = c
    apply (div_eq_iff (gaussianThresholdWeight_integral_pos hR.le A).ne').mpr
    rw [gaussianThresholdWeight_line_firstMoment,gaussianThresholdWeight_line_mass]
    unfold gaussianFirstResidual at hRoot
    linear_combination hRoot
  · exact (gaussianShiftPolynomialFunctional_line c c).trans (sub_self _)
  · intro d hd
    rw [gaussianShiftPolynomialFunctional_line]
    exact sub_pos.mpr hd

end Paper

