import Paper.GaussianTailHermite
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory Set Filter Topology Polynomial
open scoped NNReal

theorem standardGaussianDensity_eq (x : ℝ) :
    standardGaussianDensity x = (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(1/2 : ℝ)*x^2) := by
  simp only [standardGaussianDensity,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  congr 2
  ring

theorem gaussianSurvival_eq_integral_Ioi (r : ℝ) :
    gaussianSurvival r = ∫ x in Ioi r, standardGaussianDensity x := by
  simpa only [gaussianSurvival,eval_one,mul_one] using integral_standardGaussian_polynomial_Ioi_density 1 r

theorem gaussianSurvival_zero : gaussianSurvival 0 = 1/2 := by
  rw [gaussianSurvival_eq_integral_Ioi]
  simp_rw [standardGaussianDensity_eq]
  rw [integral_const_mul,integral_gaussian_Ioi,
    show Real.pi/(1/2)=2*Real.pi by ring]
  have h : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem integrable_standardGaussianDensity : Integrable standardGaussianDensity := by
  simpa only [eval_one,mul_one] using integrable_standardGaussianDensity_mul_polynomial 1

theorem gaussianSurvival_eq_half_sub_integral (r : ℝ) :
    gaussianSurvival r = 1/2-(∫ x in 0..r, standardGaussianDensity x) := by
  have h₀ := intervalIntegral_tendsto_integral_Ioi 0 integrable_standardGaussianDensity.integrableOn tendsto_id
  have hr := (intervalIntegral_tendsto_integral_Ioi r integrable_standardGaussianDensity.integrableOn
    tendsto_id).const_add (∫ x in 0..r, standardGaussianDensity x)
  have he : (fun u : ℝ => ∫ x in 0..u, standardGaussianDensity x) =ᶠ[atTop]
      fun u => (∫ x in 0..r, standardGaussianDensity x)+(∫ x in r..u, standardGaussianDensity x) :=
    Filter.Eventually.of_forall fun _ =>
      (intervalIntegral.integral_add_adjacent_intervals integrable_standardGaussianDensity.intervalIntegrable
        integrable_standardGaussianDensity.intervalIntegrable).symm
  have hEq := tendsto_nhds_unique (h₀.congr' he) hr
  rw [← gaussianSurvival_eq_integral_Ioi,gaussianSurvival_zero,← gaussianSurvival_eq_integral_Ioi] at hEq
  linarith only [hEq]

theorem hasDerivAt_standardGaussianDensity (x : ℝ) :
    HasDerivAt standardGaussianDensity (-x*standardGaussianDensity x) x := by
  simpa only [standardGaussianDensity,sub_zero] using hasDerivAt_gaussianPDFReal_unit 0 x

theorem continuous_standardGaussianDensity : Continuous standardGaussianDensity :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_standardGaussianDensity x).continuousAt

theorem hasDerivAt_gaussianSurvival (x : ℝ) :
    HasDerivAt gaussianSurvival (-standardGaussianDensity x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
    integrable_standardGaussianDensity.intervalIntegrable
    continuous_standardGaussianDensity.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_standardGaussianDensity.continuousAt
  rw [show gaussianSurvival = (fun u => 1/2-(∫ t in 0..u, standardGaussianDensity t)) from
    funext gaussianSurvival_eq_half_sub_integral]
  exact h.const_sub _

theorem continuous_gaussianSurvival : Continuous gaussianSurvival :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gaussianSurvival x).continuousAt

private theorem gaussianDensityNormalizer_inv_le_one :
    (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 := by
  have hs : 1 ≤ Real.sqrt (2*Real.pi) := by
    have hh := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
    have hp := Real.sqrt_nonneg (2*Real.pi)
    have hπ : (3 : ℝ) < Real.pi := (by norm_num : (3 : ℝ) < 3.14159265358979323846).trans Real.pi_gt_d20
    nlinarith only [hh,hp,hπ]
  exact inv_le_one_of_one_le₀ hs

theorem standardGaussianDensity_nonneg (x : ℝ) : 0 ≤ standardGaussianDensity x :=
  gaussianPDFReal_nonneg 0 1 x

theorem standardGaussianDensity_le_one (x : ℝ) : standardGaussianDensity x ≤ 1 := by
  rw [standardGaussianDensity_eq]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg x)))
    (by positivity)).trans ?_
  rw [mul_one]
  exact gaussianDensityNormalizer_inv_le_one

theorem abs_mul_standardGaussianDensity_le_one (x : ℝ) : |x| * standardGaussianDensity x ≤ 1 := by
  have hExp : |x| ≤ Real.exp ((1/2 : ℝ)*x^2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith only [sq_abs x,sq_nonneg (|x|-1)]
  have hProd : |x| * Real.exp (-(1/2 : ℝ)*x^2) ≤ 1 := by
    calc
      _ ≤ Real.exp ((1/2 : ℝ)*x^2)*Real.exp (-(1/2 : ℝ)*x^2) :=
        mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,show (1/2 : ℝ)*x^2+(-(1/2 : ℝ))*x^2=0 by ring,Real.exp_zero]
  rw [standardGaussianDensity_eq,← mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hProd (by positivity)).trans ?_
  rw [mul_one]
  exact gaussianDensityNormalizer_inv_le_one

theorem lipschitz_standardGaussianDensity : LipschitzWith 1 standardGaussianDensity := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_standardGaussianDensity x).differentiableAt) ?_
  intro x
  change ‖deriv standardGaussianDensity x‖ ≤ (1 : ℝ)
  rw [(hasDerivAt_standardGaussianDensity x).deriv,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_nonneg (standardGaussianDensity_nonneg x)]
  exact abs_mul_standardGaussianDensity_le_one x

theorem lipschitz_gaussianSurvival : LipschitzWith 1 gaussianSurvival := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_gaussianSurvival x).differentiableAt) ?_
  intro x
  change ‖deriv gaussianSurvival x‖ ≤ (1 : ℝ)
  rw [(hasDerivAt_gaussianSurvival x).deriv,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg (standardGaussianDensity_nonneg x)]
  exact standardGaussianDensity_le_one x

theorem hasDerivAt_standardGaussianDensity_mul_hermite (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t => standardGaussianDensity t*(realHermitePolynomial j).eval t)
      (-(standardGaussianDensity x*(realHermitePolynomial (j+1)).eval x)) x := by
  have h := (hasDerivAt_standardGaussianDensity x).mul ((realHermitePolynomial j).hasDerivAt x)
  have he : -(standardGaussianDensity x*(realHermitePolynomial (j+1)).eval x) =
      (-x*standardGaussianDensity x)*(realHermitePolynomial j).eval x+
        standardGaussianDensity x*(realHermitePolynomial j).derivative.eval x := by
    rw [realHermitePolynomial_succ,eval_sub,eval_mul,eval_X]
    ring
  rw [he]
  exact h

end Paper

