import Paper.GaussianThresholdMomentGap
import Paper.GaussianInteriorSmoothing

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped Polynomial

theorem weightedPolynomialFunctional_eq_shift_of_hermiteMoments {k : ℕ} {d : ℝ} (w : ℝ → ℝ)
    (hw : ∀ p : ℝ[X], Integrable (fun x => p.eval x*w x) standardGaussian)
    (hZ : (∫ x, w x ∂standardGaussian) ≠ 0)
    (h : ∀ j : Fin k, (∫ x, (realHermitePolynomial (j.val+1)).eval x*w x ∂standardGaussian) /
      (∫ x, w x ∂standardGaussian) = d^(j.val+1))
    {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    weightedPolynomialFunctional w hw p = gaussianShiftPolynomialFunctional d p := by
  refine linearMap_eq_of_eq_hermite _ _ k (fun j hj => ?_) p hp
  rw [weightedPolynomialFunctional_apply,gaussianShiftPolynomialFunctional_apply]
  by_cases hz : j = 0
  · subst j
    simp [realHermitePolynomial,Polynomial.hermite_zero,hZ]
  · let i : Fin k := ⟨j-1,by omega⟩
    have hi : i.val+1 = j := by dsimp [i]; omega
    have hD : (∫ x, (realHermitePolynomial j).eval x ∂gaussianReal d 1) = d^j := by
      simp only [← hermiteEval_eq_realHermitePolynomial,integral_hermiteEval_gaussian_shift]
    rw [hD]
    simpa only [hi] using h i

theorem gaussianThresholdWeight_maximizes_polynomial {R : ℝ} (hR : 1 ≤ R) (A : ℝ[X])
    {w : ℝ → ℝ} (hw : Measurable w) (hb : ∀ x, w x ∈ Icc (1 : ℝ) R) :
    (∫ x, A.eval x*w x ∂standardGaussian) ≤
      ∫ x, A.eval x*gaussianThresholdWeight R A x ∂standardGaussian := by
  refine integral_mono ?_ (gaussianThresholdWeight_polynomial_integrable hR A A) ?_
  · refine (polynomialEval_integrable_gaussian A 0 1).mul_bdd (c := R) hw.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hb x).1)]
      exact (hb x).2
  · intro x
    change A.eval x*w x ≤ A.eval x*gaussianThresholdWeight R A x
    unfold gaussianThresholdWeight
    by_cases hx : 0 < A.eval x
    · rw [ite_eq_left hx]
      exact mul_le_mul_of_nonneg_left (hb x).2 hx.le
    · rw [ite_eq_right hx]
      exact mul_le_mul_of_nonpos_left (hb x).1 (le_of_not_gt hx)

/-- A feasible threshold whose centered supporting polynomial has positive
shifted expectation at every larger shift certifies the exact moment capacity. -/
theorem gaussianMomentCapacity_eq_of_threshold_certificate {k : ℕ} (hk : 0 < k)
    {R m : ℝ} (hR : 1 < R) (hm : 0 ≤ m) (A : ℝ[X]) (hdeg : A.natDegree ≤ k)
    (hMatch : ∀ j : Fin k,
      (∫ x, (realHermitePolynomial (j.val+1)).eval x*gaussianThresholdWeight R A x ∂standardGaussian) /
        (∫ x, gaussianThresholdWeight R A x ∂standardGaussian) = m^(j.val+1))
    (hzero : gaussianShiftPolynomialFunctional m A = 0)
    (hgreater : ∀ d, m < d → 0 < gaussianShiftPolynomialFunctional d A) :
    gaussianMomentCapacity k R = m := by
  let w := gaussianThresholdWeight R A
  have hCenter : (∫ x, A.eval x*w x ∂standardGaussian) = 0 := by
    have he := weightedPolynomialFunctional_eq_shift_of_hermiteMoments w
      (gaussianThresholdWeight_polynomial_integrable hR.le A)
      (gaussianThresholdWeight_integral_pos hR.le A).ne' hMatch hdeg
    rw [weightedPolynomialFunctional_apply,hzero] at he
    exact (div_eq_zero_iff.mp he).resolve_right (gaussianThresholdWeight_integral_pos hR.le A).ne'
  have hmem : m ∈ momentCurveGains (gaussianMomentBody k R) := by
    refine ⟨hm,(mem_gaussianMomentBody_iff hR.le _).mpr ?_⟩
    exact ⟨w,measurable_gaussianThresholdWeight R A,gaussianThresholdWeight_bounds hR.le A,
      fun j => (hMatch j).symm⟩
  let d := gaussianMomentCapacity k R
  have hMax := (gaussianMomentCapacity_pos_and_isGreatest hk hR).2
  refine le_antisymm ?_ (hMax.2 hmem)
  by_contra! hd
  obtain ⟨v,hv,hb,hMom⟩ := (mem_gaussianMomentBody_iff hR.le _).mp hMax.1.2
  have hInt (p : ℝ[X]) : Integrable (fun x => p.eval x*v x) standardGaussian := by
    refine (polynomialEval_integrable_gaussian p 0 1).mul_bdd (c := R) hv.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hb x).1)]
      exact (hb x).2
  have hZ : 0 < ∫ x, v x ∂standardGaussian := by
    have he := integral_mono (integrable_const (1 : ℝ)) (integrable_of_weight_bounds (μ := standardGaussian) hv hb)
      (fun x => (hb x).1)
    exact zero_lt_one.trans_le (by simpa using he)
  have hL := weightedPolynomialFunctional_eq_shift_of_hermiteMoments v hInt hZ.ne'
    (fun j => (hMom j).symm) hdeg
  rw [weightedPolynomialFunctional_apply] at hL
  have hu := gaussianThresholdWeight_maximizes_polynomial hR.le A hv hb
  rw [show (∫ x, A.eval x*gaussianThresholdWeight R A x ∂standardGaussian) = 0 from hCenter] at hu
  exact (hgreater d hd).not_ge (hL ▸ div_nonpos_of_nonpos_of_nonneg hu hZ.le)

end Paper

