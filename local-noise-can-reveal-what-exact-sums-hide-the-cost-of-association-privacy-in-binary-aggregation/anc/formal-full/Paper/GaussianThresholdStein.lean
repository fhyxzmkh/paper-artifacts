import Paper.GaussianSupportingPolynomial
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory Set Filter Topology Polynomial
open scoped BigOperators Polynomial ENNReal NNReal

theorem hasDerivAt_gaussianPDFReal_unit (μ x : ℝ) :
    HasDerivAt (gaussianPDFReal μ 1) (-(x-μ)*gaussianPDFReal μ 1 x) x := by
  have h := ((((hasDerivAt_id x).sub_const μ).pow 2).neg.div_const (2 : ℝ)).exp
  convert h.const_mul (Real.sqrt (2*Real.pi))⁻¹ using 1
  · funext y
    simp [gaussianPDFReal]
  · simp [gaussianPDFReal]
    ring

noncomputable def gaussianThresholdPrimitive (A : ℝ[X]) (R μ : ℝ) (x : ℝ) : ℝ :=
  (A.eval x+(R-1)*max (A.eval x) 0)*gaussianPDFReal μ 1 x

noncomputable def gaussianThresholdDerivative (A : ℝ[X]) (R μ : ℝ) (x : ℝ) : ℝ :=
  (A.derivative.eval x-(x-μ)*A.eval x)*gaussianThresholdWeight R A x*gaussianPDFReal μ 1 x

private theorem continuous_gaussianThresholdPrimitive (A : ℝ[X]) (R μ : ℝ) :
    Continuous (gaussianThresholdPrimitive A R μ) := by
  unfold gaussianThresholdPrimitive gaussianPDFReal
  fun_prop

private theorem hasDerivAt_gaussianThresholdPrimitive (A : ℝ[X]) (R μ x : ℝ)
    (hx : A.eval x ≠ 0) :
    HasDerivAt (gaussianThresholdPrimitive A R μ) (gaussianThresholdDerivative A R μ x) x := by
  have h := (A.hasDerivAt x).mul (hasDerivAt_gaussianPDFReal_unit μ x)
  by_cases h₀ : 0 < A.eval x
  · have hpos : ∀ᶠ y in 𝓝 x, 0 < A.eval y :=
      A.continuous.continuousAt.eventually (lt_mem_nhds h₀)
    have he : gaussianThresholdPrimitive A R μ =ᶠ[𝓝 x] fun y => R*(A.eval y*gaussianPDFReal μ 1 y) := by
      filter_upwards [hpos] with y hy
      rw [gaussianThresholdPrimitive,max_eq_left hy.le]
      ring
    have H := (h.const_mul R).congr_of_eventuallyEq he
    convert H using 1
    rw [gaussianThresholdDerivative,gaussianThresholdWeight,ite_eq_left h₀]
    ring
  · have hneg : A.eval x < 0 := lt_of_le_of_ne (le_of_not_gt h₀) hx
    have hN : ∀ᶠ y in 𝓝 x, A.eval y < 0 :=
      A.continuous.continuousAt.eventually (gt_mem_nhds hneg)
    have he : gaussianThresholdPrimitive A R μ =ᶠ[𝓝 x] fun y => A.eval y*gaussianPDFReal μ 1 y := by
      filter_upwards [hN] with y hy
      rw [gaussianThresholdPrimitive,max_eq_right hy.le,mul_zero,add_zero]
    have H := h.congr_of_eventuallyEq he
    convert H using 1
    rw [gaussianThresholdDerivative,gaussianThresholdWeight,ite_eq_right h₀,mul_one]
    ring

private theorem abs_eval_polynomial_bound (A : ℝ[X]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |A.eval x| ≤ B*(1+|x|^A.natDegree) := by
  let a (j : Fin (A.natDegree+1)) := A.coeff j.val
  refine ⟨∑ j, |a j|,Finset.sum_nonneg (fun j _ => abs_nonneg (a j)),fun x => ?_⟩
  rw [← powerCoeffEval_coeff_eq_eval (p := A) le_rfl x]
  exact powerCoeffEval_abs_le a x

theorem tendsto_gaussianThresholdPrimitive_zero (A : ℝ[X]) (R μ : ℝ)
    {u : Filter ℝ} (hu : Tendsto (fun x : ℝ => |x|) u atTop) :
    Tendsto (gaussianThresholdPrimitive A R μ) u (𝓝 0) := by
  obtain ⟨B,hB,hP⟩ := abs_eval_polynomial_bound A
  let C := (1+|R-1|)*B*(Real.sqrt (2*Real.pi))⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  have hExp (d : ℕ) : Tendsto (fun x : ℝ => |x|^d*Real.exp (-|x|/2)) u (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => x^d*Real.exp (-((1/2 : ℝ)*x))) atTop (𝓝 0) := by
      have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) (1/2) (by norm_num)
      simpa only [Real.rpow_natCast,neg_mul] using he
    convert H.comp hu using 1
    funext x
    change _ = |x|^d*Real.exp (-((1/2 : ℝ)*|x|))
    congr 2
    ring
  have he : Tendsto (fun x : ℝ => Real.exp (-|x|/2)) u (𝓝 0) := by
    simpa only [pow_zero,one_mul] using hExp 0
  have hd : Tendsto (fun x : ℝ => C*((1+|x|^A.natDegree)*Real.exp (-|x|/2))) u (𝓝 0) := by
    simpa only [add_zero, mul_zero, add_mul, one_mul] using ((he.add (hExp A.natDegree)).const_mul C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hd
  filter_upwards [hu.eventually (eventually_ge_atTop (4+2*|μ|))] with x hx
  have htri : |x| ≤ |x-μ|+|μ| := by simpa only [sub_add_cancel] using abs_add_le (x-μ) μ
  have hx4 : (4 : ℝ) ≤ |x| := by linarith [abs_nonneg μ]
  have hxs : |x|/2 ≤ |x-μ| := by linarith
  have hsq : |x| ≤ (x-μ)^2 := by
    have hs := pow_le_pow_left₀ (show 0 ≤ |x|/2 by positivity) hxs 2
    rw [sq_abs] at hs
    nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx4)]
  have hD : Real.exp (-(x-μ)^2/2) ≤ Real.exp (-|x|/2) := Real.exp_le_exp.mpr (by linarith)
  have hA : |A.eval x+(R-1)*max (A.eval x) 0| ≤ (1+|R-1|)*|A.eval x| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ max (A.eval x) 0 from le_max_right _ _)]
    have hmax : max (A.eval x) 0 ≤ |A.eval x| := max_le (le_abs_self _) (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hmax (abs_nonneg (R-1))]
  rw [Real.norm_eq_abs,gaussianThresholdPrimitive,abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  refine (mul_le_mul_of_nonneg_right (hA.trans
    (mul_le_mul_of_nonneg_left (hP x) (by positivity))) (gaussianPDFReal_nonneg _ _ _)).trans ?_
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one]
  unfold C
  calc
    _ = ((1+|R-1|)*B*(Real.sqrt (2*Real.pi))⁻¹)*(1+|x|^A.natDegree)*Real.exp (-(x-μ)^2/2) := by ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hD (by positivity)

private theorem integrable_threshold_test (A : ℝ[X]) {R : ℝ} (hR : 1 ≤ R) (μ : ℝ) :
    Integrable (fun x => (A.derivative.eval x-(x-μ)*A.eval x)*gaussianThresholdWeight R A x)
      (gaussianReal μ 1) := by
  let p := A.derivative-(X-C μ)*A
  have h : Integrable (fun x => p.eval x) (gaussianReal μ 1) :=
    polynomialEval_integrable_gaussian p μ 1
  have hs : ∀ᵐ x ∂gaussianReal μ 1, ‖gaussianThresholdWeight R A x‖ ≤ R :=
    Filter.Eventually.of_forall fun x => by
      unfold gaussianThresholdWeight
      split
      · rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hR)]
      · simpa using hR
  have hi := h.mul_bdd (measurable_gaussianThresholdWeight R A).aestronglyMeasurable hs
  simpa only [p,eval_sub,eval_mul,eval_X,eval_C] using hi

private theorem integrable_gaussianThresholdDerivative (A : ℝ[X]) {R : ℝ} (hR : 1 ≤ R) (μ : ℝ) :
    Integrable (gaussianThresholdDerivative A R μ) volume := by
  have h := integrable_threshold_test A hR μ
  rw [gaussianReal_of_var_ne_zero μ (show (1 : ℝ≥0) ≠ 0 by norm_num)] at h
  have hf := (measurable_gaussianPDF μ 1).aemeasurable (μ := (volume : Measure ℝ))
  have htop : ∀ᵐ x ∂(volume : Measure ℝ), gaussianPDF μ 1 x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have H := (integrable_withDensity_iff_integrable_smul₀' hf htop).mp h
  convert H using 1
  funext x
  simp only [gaussianThresholdDerivative,gaussianPDF,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul]
  ring

/-- Gaussian integration by parts for the supporting-polynomial threshold,
with the primitive continuous at all roots of the polynomial. -/
theorem integral_gaussianThresholdWeight_stein (A : ℝ[X]) (hA : A ≠ 0) {R : ℝ} (hR : 1 ≤ R)
    (μ : ℝ) :
    (∫ x, ((x-μ)*A.eval x-A.derivative.eval x)*gaussianThresholdWeight R A x ∂gaussianReal μ 1) = 0 := by
  let F := gaussianThresholdPrimitive A R μ
  let f := gaussianThresholdDerivative A R μ
  have hI := integrable_gaussianThresholdDerivative A hR μ
  have hcont := continuous_gaussianThresholdPrimitive A R μ
  have hzero : (∫ x, f x) = 0 := by
    have hRel : ∀ᶠ u : ℝ in atTop, (∫ x in -u..u, f x) = F u-F (-u) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      exact integral_eq_of_hasDerivAt_off_countable_of_le F f (by linarith)
        (Polynomial.finite_setOfPred_isRoot hA).countable hcont.continuousOn
        (fun x hx => hasDerivAt_gaussianThresholdPrimitive A R μ x hx.2) hI.intervalIntegrable
    have hT := intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id
    have hAbs₁ : Tendsto (fun x : ℝ => |x|) atTop atTop := by
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using (abs_of_nonneg hx).symm
    have hAbs₂ : Tendsto (fun x : ℝ => |x|) atBot atTop := by
      refine tendsto_neg_atBot_atTop.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx using (abs_of_nonpos hx).symm
    have hF := (tendsto_gaussianThresholdPrimitive_zero A R μ hAbs₁).sub
      ((tendsto_gaussianThresholdPrimitive_zero A R μ hAbs₂).comp tendsto_neg_atTop_atBot)
    have hF' : Tendsto (fun u : ℝ => F u-F (-u)) atTop (𝓝 0) := by
      simpa only [sub_zero,Function.comp_def] using hF
    exact tendsto_nhds_unique (hT.congr' hRel) hF'
  rw [gaussianReal_of_var_ne_zero μ (show (1 : ℝ≥0) ≠ 0 by norm_num),
    integral_withDensity_eq_integral_toReal_smul]
  · have hNeg : (fun x => (gaussianPDF μ 1 x).toReal*
        (((x-μ)*A.eval x-A.derivative.eval x)*gaussianThresholdWeight R A x)) =
        fun x => -f x := by
      funext x
      simp only [f,gaussianThresholdDerivative,gaussianPDF,
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
      ring
    simp only [smul_eq_mul,hNeg,integral_neg,hzero,neg_zero]
  · exact measurable_gaussianPDF _ _
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

end Paper

