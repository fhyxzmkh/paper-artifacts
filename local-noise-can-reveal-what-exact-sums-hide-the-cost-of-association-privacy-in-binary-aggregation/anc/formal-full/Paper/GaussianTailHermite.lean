import Paper.GaussianThresholdStein

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory Set Filter Topology Polynomial
open scoped Polynomial ENNReal NNReal

noncomputable def standardGaussianDensity : ℝ → ℝ := gaussianPDFReal 0 1

noncomputable def gaussianSurvival (x : ℝ) : ℝ :=
  ∫ _ in Ioi x, (1 : ℝ) ∂standardGaussian

theorem realHermitePolynomial_succ (j : ℕ) :
    realHermitePolynomial (j+1) = X*realHermitePolynomial j-(realHermitePolynomial j).derivative := by
  simp only [realHermitePolynomial,Polynomial.hermite_succ,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_X,Polynomial.derivative_map]

theorem realHermitePolynomial_zero : realHermitePolynomial 0 = 1 := by
  simp [realHermitePolynomial]

theorem realHermitePolynomial_one : realHermitePolynomial 1 = X := by
  rw [realHermitePolynomial_succ 0,realHermitePolynomial_zero,derivative_one,sub_zero,mul_one]

theorem realHermitePolynomial_two : realHermitePolynomial 2 = X^2-1 := by
  rw [realHermitePolynomial_succ 1,realHermitePolynomial_one,derivative_X,pow_two]

theorem realHermitePolynomial_three : realHermitePolynomial 3 = X^3-C 3*X := by
  rw [realHermitePolynomial_succ 2,realHermitePolynomial_two,derivative_sub,derivative_one,sub_zero,
    pow_two,derivative_mul,derivative_X,one_mul,mul_one]
  rw [show (C (3 : ℝ) : ℝ[X]) = 3 by
    simpa only [Nat.cast_ofNat] using map_natCast (C : ℝ →+* ℝ[X]) 3]
  ring

theorem integrable_standardGaussianDensity_mul_polynomial (p : ℝ[X]) :
    Integrable (fun x => standardGaussianDensity x*p.eval x) volume := by
  have h := polynomialEval_integrable_gaussian p 0 1
  rw [gaussianReal_of_var_ne_zero 0 (show (1 : ℝ≥0) ≠ 0 by norm_num)] at h
  have hPdf := (measurable_gaussianPDF 0 1).aemeasurable (μ := (volume : Measure ℝ))
  have htop : ∀ᵐ x ∂(volume : Measure ℝ), gaussianPDF 0 1 x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he := (integrable_withDensity_iff_integrable_smul₀' hPdf htop).mp h
  simpa only [standardGaussianDensity,gaussianPDF,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using he

theorem integral_standardGaussian_polynomial_Ioi_density (p : ℝ[X]) (r : ℝ) :
    (∫ x in Ioi r, p.eval x ∂standardGaussian) =
      ∫ x in Ioi r, standardGaussianDensity x*p.eval x := by
  change (∫ x in Ioi r, p.eval x ∂gaussianReal 0 1) = _
  rw [gaussianReal_of_var_ne_zero 0 (show (1 : ℝ≥0) ≠ 0 by norm_num)]
  have htop : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi r), gaussianPDF 0 1 x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul' _ (measurable_gaussianPDF 0 1) htop]
  simp only [standardGaussianDensity,gaussianPDF,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul]

/-- The Gaussian integral of the next Hermite polynomial on an upper
half-line is the normal density times the preceding Hermite polynomial. -/
theorem integral_realHermitePolynomial_succ_Ioi (j : ℕ) (r : ℝ) :
    (∫ x in Ioi r, (realHermitePolynomial (j+1)).eval x ∂standardGaussian) =
      standardGaussianDensity r * (realHermitePolynomial j).eval r := by
  let A := realHermitePolynomial j
  let F (x : ℝ) := -A.eval x*standardGaussianDensity x
  let g (x : ℝ) := standardGaussianDensity x*(realHermitePolynomial (j+1)).eval x
  have hDeriv (x : ℝ) : HasDerivAt F (g x) x := by
    have hh := ((A.hasDerivAt x).neg).mul (hasDerivAt_gaussianPDFReal_unit 0 x)
    have he : g x = -A.derivative.eval x*gaussianPDFReal 0 1 x +
        (-A.eval x)*(-(x-0)*gaussianPDFReal 0 1 x) := by
      simp only [g,standardGaussianDensity,realHermitePolynomial_succ,eval_sub,eval_mul,eval_X,sub_zero,A]
      ring
    rw [he]
    exact hh
  have hAbs : Tendsto (fun x : ℝ => |x|) atTop atTop := by
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using (abs_of_nonneg hx).symm
  have hLimit : Tendsto F atTop (𝓝 0) := by
    have he := (tendsto_gaussianThresholdPrimitive_zero A 1 0 hAbs).neg
    simpa only [F,standardGaussianDensity,gaussianThresholdPrimitive,sub_self,zero_mul,add_zero,
      neg_mul,neg_zero] using he
  have hI : IntegrableOn g (Ioi r) :=
    (integrable_standardGaussianDensity_mul_polynomial (realHermitePolynomial (j+1))).integrableOn
  rw [integral_standardGaussian_polynomial_Ioi_density]
  change (∫ x in Ioi r, g x) = _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hDeriv r).continuousAt.continuousWithinAt
    (fun x _ => hDeriv x) hI hLimit]
  unfold F
  ring

end Paper

