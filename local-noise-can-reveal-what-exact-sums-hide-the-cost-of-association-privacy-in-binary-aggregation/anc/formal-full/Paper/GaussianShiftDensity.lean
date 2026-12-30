import Paper.GaussianThresholdDifference
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem gaussianPDFReal_shift_ratio (m x : ℝ) :
    gaussianPDFReal m 1 x = gaussianPDFReal 0 1 x * gaussianShiftRatio m x := by
  unfold gaussianPDFReal gaussianShiftRatio
  simp only [NNReal.coe_one,mul_one,sub_zero,mul_assoc,← Real.exp_add]
  congr 1
  ring

theorem gaussianReal_shift_eq_withDensity (m : ℝ) :
    gaussianReal m 1 = standardGaussian.withDensity (fun x => ENNReal.ofReal (gaussianShiftRatio m x)) := by
  have hm : Measurable (fun x => ENNReal.ofReal (gaussianShiftRatio m x)) := by
    unfold gaussianShiftRatio
    fun_prop
  change gaussianReal m 1 = (gaussianReal 0 1).withDensity _
  rw [gaussianReal_of_var_ne_zero m (show (1 : ℝ≥0) ≠ 0 by norm_num),
    gaussianReal_of_var_ne_zero 0 (show (1 : ℝ≥0) ≠ 0 by norm_num),
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hm]
  congr 1
  funext x
  change ENNReal.ofReal (gaussianPDFReal m 1 x) =
    ENNReal.ofReal (gaussianPDFReal 0 1 x)*ENNReal.ofReal (gaussianShiftRatio m x)
  rw [gaussianPDFReal_shift_ratio m x,ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

theorem integral_shift_eq_ratio (m : ℝ) (g : ℝ → ℝ) :
    (∫ x, g x ∂gaussianReal m 1) = ∫ x, gaussianShiftRatio m x*g x ∂standardGaussian := by
  rw [gaussianReal_shift_eq_withDensity,integral_withDensity_eq_integral_toReal_smul]
  · simp only [gaussianShiftRatio,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  · unfold gaussianShiftRatio
    fun_prop
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem integrable_gaussianShiftRatio_mul (m : ℝ) {g : ℝ → ℝ} (hg : Integrable g (gaussianReal m 1)) :
    Integrable (fun x => gaussianShiftRatio m x*g x) standardGaussian := by
  have hf : Measurable (fun x => ENNReal.ofReal (gaussianShiftRatio m x)) := by
    unfold gaussianShiftRatio
    fun_prop
  rw [gaussianReal_shift_eq_withDensity] at hg
  have hi := (integrable_withDensity_iff_integrable_smul₀' hf.aemeasurable
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hg
  simpa only [gaussianShiftRatio,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul] using hi

end Paper

