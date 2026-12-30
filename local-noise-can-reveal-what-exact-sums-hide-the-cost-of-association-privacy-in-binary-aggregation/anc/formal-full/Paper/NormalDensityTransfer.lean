import Paper.LatticeJitterLimit
import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

theorem gaussianPDFReal_unit_eq_standardNormalDensity (m z : ℝ) :
    gaussianPDFReal m 1 z = standardNormalDensity (z-m) := by
  rw [gaussianPDFReal_def,standardNormalDensity]
  norm_num
  ring

theorem gaussianReal_unit_integral_density (m : ℝ) (f : ℝ → ℝ) :
    (∫ z, f z ∂gaussianReal m 1) = ∫ z, standardNormalDensity (z-m) * f z := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp_rw [gaussianPDFReal_unit_eq_standardNormalDensity, smul_eq_mul]

theorem integrable_standardNormalDensity_translate (m : ℝ) :
    Integrable (fun z => standardNormalDensity (z-m)) := by
  have he : (fun z => standardNormalDensity (z-m)) = gaussianPDFReal m 1 :=
    funext (fun z => (gaussianPDFReal_unit_eq_standardNormalDensity m z).symm)
  rw [he]
  exact integrable_gaussianPDFReal m 1

theorem standardNormalDensity_translate_L1_tendsto {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z, |standardNormalDensity (z-c j) - standardNormalDensity z|)
      atTop (𝓝 0) := by
  refine tendsto_integral_abs_sub_of_tendsto_ae_of_normalized volume _ _
    (Eventually.of_forall fun j => integrable_standardNormalDensity_translate (c j))
    integrable_standardNormalDensity ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun j => ae_of_all _ fun z => by unfold standardNormalDensity; positivity
  · exact ae_of_all _ fun z => by unfold standardNormalDensity; positivity
  · exact Eventually.of_forall fun j => integral_sub_right_eq_self standardNormalDensity (c j)
  · apply ae_of_all
    intro z
    have ht := (tendsto_const_nhds (x := z)).sub hc
    have h := (continuous_standardNormalDensity.tendsto (z-0)).comp ht
    change Tendsto (fun j => standardNormalDensity (z-c j)) atTop
      (𝓝 (standardNormalDensity (z-0))) at h
    simpa only [sub_zero] using h

theorem standardNormalDensity_translate_L1_shift (a b : ℝ) :
    (∫ z, |standardNormalDensity (z-a) - standardNormalDensity (z-b)|) =
      ∫ z, |standardNormalDensity (z-(a-b)) - standardNormalDensity z| := by
  let f (z : ℝ) := |standardNormalDensity (z-(a-b))-standardNormalDensity z|
  have h (z : ℝ) : |standardNormalDensity (z-a) - standardNormalDensity (z-b)| = f (z-b) := by
    unfold f
    rw [show z-b-(a-b)=z-a by ring]
  simp_rw [h]
  exact integral_sub_right_eq_self f b

end Paper
