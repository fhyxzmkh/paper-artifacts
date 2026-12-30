import Paper.GaussianShiftDensity
import Paper.GaussianThresholdAttainer

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace Paper

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators Polynomial NNReal

theorem gaussianThresholdWeight_bounds {R : ℝ} (hR : 1 ≤ R) (A : ℝ[X]) (x : ℝ) :
    gaussianThresholdWeight R A x ∈ Icc (1 : ℝ) R := by
  unfold gaussianThresholdWeight
  split <;> simp [hR]

theorem gaussianThresholdWeight_integral_pos {R : ℝ} (hR : 1 ≤ R) (A : ℝ[X]) :
    0 < ∫ x, gaussianThresholdWeight R A x ∂standardGaussian := by
  have hI := integrable_of_weight_bounds (μ := standardGaussian) (measurable_gaussianThresholdWeight R A)
    (gaussianThresholdWeight_bounds hR A)
  have hm := integral_mono (integrable_const (1 : ℝ)) hI
    (fun x => (gaussianThresholdWeight_bounds hR A x).1)
  exact zero_lt_one.trans_le (by simpa using hm)

theorem gaussianThresholdWeight_polynomial_integrable {R : ℝ} (hR : 1 ≤ R) (A p : ℝ[X]) :
    Integrable (fun x => p.eval x*gaussianThresholdWeight R A x) standardGaussian := by
  apply (polynomialEval_integrable_gaussian p 0 1).mul_bdd
    (measurable_gaussianThresholdWeight R A).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (gaussianThresholdWeight_bounds hR A x).1)]
    exact (gaussianThresholdWeight_bounds hR A x).2

noncomputable def thresholdPolynomialFunctional {R : ℝ} (hR : 1 ≤ R) (A : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ :=
  weightedPolynomialFunctional (gaussianThresholdWeight R A) (gaussianThresholdWeight_polynomial_integrable hR A)

noncomputable def cutSetPolynomial (J : Finset ℝ) : ℝ[X] :=
  ∏ c ∈ J, (C c-X)

theorem cutSetPolynomial_eval (J : Finset ℝ) (x : ℝ) :
    (cutSetPolynomial J).eval x = ∏ c ∈ J, (c-x) := by
  change (Polynomial.evalRingHom x) (∏ c ∈ J, (C c-X)) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro c _
  change (C c-X).eval x = c-x
  rw [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]

theorem cutSetPolynomial_natDegree_le (J : Finset ℝ) : (cutSetPolynomial J).natDegree ≤ J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [cutSetPolynomial]
  | insert c J hc ih =>
    unfold cutSetPolynomial at *
    rw [Finset.prod_insert hc,Finset.card_insert_of_notMem hc]
    apply natDegree_mul_le.trans
    have h : (C c-X : ℝ[X]).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (by simp)
    omega

theorem gaussianThresholdDifference_moment_gap {R m : ℝ} (hR : 1 ≤ R) (hm : 0 < m)
    {A : ℝ[X]} (hA : A ≠ 0) :
    ∃ J : Finset ℝ, J.card ≤ A.natDegree+2 ∧ Odd J.card ∧
      gaussianShiftPolynomialFunctional m (cutSetPolynomial J) <
        thresholdPolynomialFunctional hR A (cutSetPolynomial J) := by
  let w := gaussianThresholdWeight R A
  let Z := ∫ x, w x ∂standardGaussian
  have hZ : 0 < Z := gaussianThresholdWeight_integral_pos hR A
  obtain ⟨J,_,hJ,hOdd,hsgn⟩ := exists_gaussianThresholdDifference_signProduct hR hZ hm hA
  let p := cutSetPolynomial J
  let g (x : ℝ) := p.eval x*gaussianThresholdDifference R Z m A x
  have hSupp : ∀ᵐ x ∂standardGaussian, x ∉ gaussianThresholdCuts R Z m A := by
    rw [ae_iff]
    apply gaussianReal_absolutelyContinuous (0 : ℝ) (by norm_num : (1 : ℝ≥0) ≠ 0)
    simpa [not_not] using
      (gaussianThresholdCuts R Z m A).finite_toSet.countable.measure_zero (μ := (volume : Measure ℝ))
  have hp : ∀ᵐ x ∂standardGaussian, 0 < g x := by
    filter_upwards [hSupp] with x hx
    rw [show g x = (cutSetPolynomial J).eval x*gaussianThresholdDifference R Z m A x from rfl,
      cutSetPolynomial_eval,mul_comm]
    exact hsgn x hx
  have hpw : Integrable (fun x => p.eval x*w x) standardGaussian :=
    gaussianThresholdWeight_polynomial_integrable hR A p
  have hpr : Integrable (fun x => p.eval x*gaussianShiftRatio m x) standardGaussian := by
    have h := integrable_gaussianShiftRatio_mul m (polynomialEval_integrable_gaussian p m 1)
    simpa only [mul_comm] using h
  have hfirst : Integrable (fun x => p.eval x*(w x/Z)) standardGaussian := by
    simpa only [← mul_div_assoc] using hpw.div_const Z
  have hInt : Integrable g standardGaussian := by
    unfold g gaussianThresholdDifference
    simp only [mul_sub]
    exact hfirst.sub hpr
  have hpos : 0 < ∫ x, g x ∂standardGaussian := by
    by_contra! h
    have hn : 0 ≤ᵐ[standardGaussian] g := hp.mono fun _ hx => hx.le
    have hz := le_antisymm h (integral_nonneg_of_ae hn)
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hInt).mp hz
    have hfalse : ∀ᵐ x ∂standardGaussian, False := by
      filter_upwards [hp,hzero] with x hx hy
      exact hx.ne' hy
    rw [ae_iff] at hfalse
    have hAll : {x : ℝ | ¬False} = univ := by ext; simp
    rw [hAll,measure_univ] at hfalse
    exact one_ne_zero hfalse
  refine ⟨J,hJ,hOdd,?_⟩
  unfold g gaussianThresholdDifference at hpos
  simp only [mul_sub,← mul_div_assoc] at hpos
  rw [integral_sub (hpw.div_const _) hpr,integral_div] at hpos
  have hr : (∫ x, p.eval x*gaussianShiftRatio m x ∂standardGaussian) =
      gaussianShiftPolynomialFunctional m p := by
    calc
      _ = ∫ x, gaussianShiftRatio m x*p.eval x ∂standardGaussian :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
      _ = _ := (integral_shift_eq_ratio m (fun x => p.eval x)).symm
  rw [hr] at hpos
  exact sub_pos.mp hpos

end Paper

