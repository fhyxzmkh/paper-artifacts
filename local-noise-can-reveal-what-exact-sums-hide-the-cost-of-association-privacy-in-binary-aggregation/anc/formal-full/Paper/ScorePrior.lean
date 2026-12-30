import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace Paper.Score

/-- Square root of the cosine-squared prior density on the localization interval. -/
noncomputable def priorAmplitude (a θ : ℝ) : ℝ :=
  Real.cos (Real.pi / (2 * a) * θ) / Real.sqrt a

noncomputable def priorSlope (a θ : ℝ) : ℝ :=
  (-Real.sin (Real.pi / (2 * a) * θ) * (Real.pi / (2 * a))) / Real.sqrt a

theorem priorAmplitude_hasDerivAt (a θ : ℝ) :
    HasDerivAt (priorAmplitude a) (priorSlope a θ) θ := by
  change HasDerivAt (fun z => Real.cos (Real.pi / (2 * a) * z) / Real.sqrt a) _ _
  simpa only [priorSlope, id_eq, mul_one] using
    (((hasDerivAt_id θ).const_mul (Real.pi / (2 * a))).cos).div_const (Real.sqrt a)

theorem continuous_priorAmplitude (a : ℝ) : Continuous (priorAmplitude a) := by
  unfold priorAmplitude
  fun_prop

theorem continuous_priorSlope (a : ℝ) : Continuous (priorSlope a) := by
  unfold priorSlope
  fun_prop

theorem priorAmplitude_sq {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    priorAmplitude a θ ^ 2 = Real.cos (Real.pi / (2 * a) * θ) ^ 2 / a := by
  simp only [priorAmplitude, div_pow, Real.sq_sqrt ha.le]

private theorem scale_prior_right {a : ℝ} (ha : 0 < a) :
    Real.pi / (2 * a) * a = Real.pi / 2 := by field_simp

theorem priorAmplitude_right {a : ℝ} (ha : 0 < a) : priorAmplitude a a = 0 := by
  simp [priorAmplitude, scale_prior_right ha, Real.cos_pi_div_two]

theorem priorAmplitude_left {a : ℝ} (ha : 0 < a) : priorAmplitude a (-a) = 0 := by
  simp [priorAmplitude, scale_prior_right ha, Real.cos_pi_div_two]

theorem integral_priorAmplitude_sq {a : ℝ} (ha : 0 < a) :
    (∫ θ in -a..a, priorAmplitude a θ ^ 2) = 1 := by
  let c := Real.pi / (2 * a)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hright : c * a = Real.pi / 2 := scale_prior_right ha
  have hleft : c * (-a) = -(Real.pi / 2) := by rw [mul_neg, hright]
  simp_rw [priorAmplitude_sq ha, div_eq_mul_inv]
  change (∫ θ in -a..a, Real.cos (c * θ) ^ 2 * a⁻¹) = _
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc,
    hleft, hright, integral_cos_sq]
  simp only [Real.cos_pi_div_two, Real.cos_neg, zero_mul, zero_sub, smul_eq_mul]
  dsimp [c]
  field_simp [ha.ne', Real.pi_ne_zero]
  ring

/-- The prior contributes π²/a² to the integrated information. The formula
uses its square-root density to include the zero-density endpoints. -/
theorem integral_prior_information {a : ℝ} (ha : 0 < a) :
    (∫ θ in -a..a, 4 * priorSlope a θ ^ 2) = Real.pi ^ 2 / a ^ 2 := by
  let c := Real.pi / (2 * a)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hright : c * a = Real.pi / 2 := scale_prior_right ha
  have hleft : c * (-a) = -(Real.pi / 2) := by rw [mul_neg, hright]
  have hf (θ : ℝ) : 4 * priorSlope a θ ^ 2 = (4 * c ^ 2 / a) * Real.sin (c * θ) ^ 2 := by
    change 4 * ((-Real.sin (c * θ) * c) / Real.sqrt a) ^ 2 = _
    rw [div_pow, mul_pow, neg_sq, Real.sq_sqrt ha.le]
    ring
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc,
    hleft, hright, integral_sin_sq]
  simp only [Real.cos_pi_div_two, Real.cos_neg, mul_zero, sub_zero, sub_neg_eq_add, smul_eq_mul]
  dsimp [c]
  field_simp [ha.ne', Real.pi_ne_zero]
  ring

end Paper.Score
