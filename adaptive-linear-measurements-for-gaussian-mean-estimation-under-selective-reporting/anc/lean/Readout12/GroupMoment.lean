import Readout12.Ideal
import Readout12.Averages
import Readout12.QuantizerMoments
import Readout12.Weight
import Readout12.ConditionalMoments

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel.Readout12
noncomputable section

abbrev GroupCoins := Fin groupCount → ℝ
abbrev groupCoinLaw : Measure GroupCoins := copies unitNoise groupCount

def residualVector (x : Sample) (j : Fin groupCount) : ℝ :=
  signedGroupTotal x j - √2 * signedSamplePilot x

def roundedWeights (x : Sample) (u : GroupCoins) (j : Fin groupCount) : ℝ :=
  readoutWeight (quantize contrastHalfRange (signedGroupContrast x j) (u j))

def groupErrorTerm (x : Sample) (j : Fin groupCount) (u : ℝ) : ℝ :=
  (gain / groupCount * residualVector x j) *
    (readoutWeight (quantize contrastHalfRange (signedGroupContrast x j) u) -
      readoutWeight (signedGroupContrast x j))

def groupStage (x : Sample) (μ : ℝ) (u : GroupCoins) : ℝ :=
  ideal x - μ + ∑ j, groupErrorTerm x j (u j)

private theorem sum_scaled_products {k : ℕ} (a : ℝ) (u v w : Fin k → ℝ) :
    (∑ j, (a / k * w j) * (u j - v j)) =
      a * ((∑ j, (u j - v j) * w j) / k) := by
  calc
    _ = (a / k) * ∑ j, (u j - v j) * w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    _ = _ := by ring

theorem groupStage_eq_average (x : Sample) (μ : ℝ) (u : GroupCoins) :
    groupStage x μ u = ideal x - μ +
      gain * avg (fun j => (roundedWeights x u j - signedSampleWeight x j) * residualVector x j) :=
  congrArg (fun z : ℝ => ideal x - μ + z)
    (sum_scaled_products gain (roundedWeights x u) (signedSampleWeight x) (residualVector x))

theorem quantize_at_meas (r x : ℝ) : Measurable (quantize r x) :=
  (decode_measurable r).comp (encode_at_measurable r x)

theorem roundedWeights_meas (x : Sample) (j : Fin groupCount) :
    Measurable (fun u => roundedWeights x u j) :=
  readoutWeight_meas.comp
    ((quantize_at_meas _ _).comp (measurable_pi_apply j))

theorem groupErrorTerm_meas (x : Sample) (j : Fin groupCount) :
    Measurable (groupErrorTerm x j) := by
  unfold groupErrorTerm
  exact ((readoutWeight_meas.comp (quantize_at_meas _ _)).sub_const _).const_mul _

private theorem group_sum_meas {k : ℕ} (b : ℝ) (f : Fin k → ℝ → ℝ)
    (hf : ∀ j, Measurable (f j)) :
    Measurable (fun u : Fin k → ℝ => b + ∑ j, f j (u j)) :=
  (Finset.measurable_sum _ fun j _ => (hf j).comp (measurable_pi_apply j)).const_add _

theorem groupStage_meas (x : Sample) (μ : ℝ) : Measurable (groupStage x μ) :=
  group_sum_meas (ideal x - μ) (groupErrorTerm x) (groupErrorTerm_meas x)

private theorem groupErrorTerm_lp (x : Sample) (j : Fin groupCount) :
    MemLp (groupErrorTerm x j) 2 unitNoise := by
  apply (memLp_two_iff_integrable_sq (groupErrorTerm_meas x j).aestronglyMeasurable).mpr
  exact quantize_map_integrable _ _ (fun z =>
    ((gain / groupCount * residualVector x j) *
      (readoutWeight z - readoutWeight (signedGroupContrast x j)))^2)

private theorem groupErrorTerm_mean (x : Sample) (j : Fin groupCount)
    (hD : signedGroupContrast x j ∈ Icc (-contrastHalfRange) contrastHalfRange) :
    |∫ u, groupErrorTerm x j u ∂unitNoise| ≤
      (gain / groupCount) * |residualVector x j| * (0.8 * contrastVariance) := by
  have hb := readoutWeight_roundBias hD
  unfold groupErrorTerm
  rw [integral_const_mul, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg gain_range.1 groupCount_pos.le)]
  exact mul_le_mul_of_nonneg_left hb
    (mul_nonneg (div_nonneg gain_range.1 groupCount_pos.le) (abs_nonneg _))

private theorem groupErrorTerm_variance (x : Sample) (j : Fin groupCount) :
    variance (groupErrorTerm x j) unitNoise ≤
      (gain / groupCount * residualVector x j)^2 * contrastVariance := by
  let f := fun u => readoutWeight (quantize contrastHalfRange (signedGroupContrast x j) u)
  have mf : Measurable f := readoutWeight_meas.comp (quantize_at_meas _ _)
  unfold groupErrorTerm
  change variance (fun u => (gain / groupCount * residualVector x j) *
    (f u - readoutWeight (signedGroupContrast x j))) unitNoise ≤ _
  rw [variance_const_mul, variance_sub_const mf.aestronglyMeasurable, variance_eq_integral mf.aemeasurable]
  exact mul_le_mul_of_nonneg_left
    (readoutWeight_roundVariance (signedGroupContrast x j))
    (sq_nonneg _)

private theorem groupError_mean (x : Sample)
    (hD : ∀ j, signedGroupContrast x j ∈ Icc (-contrastHalfRange) contrastHalfRange)
    (hR : rms (residualVector x) ≤ 1.5) :
    |∑ j, ∫ u, groupErrorTerm x j u ∂unitNoise| ≤ biasBound := by
  have hv : 0 ≤ 0.8 * contrastVariance := mul_nonneg (by norm_num) (sq_nonneg _)
  calc
    _ ≤ ∑ j, |∫ u, groupErrorTerm x j u ∂unitNoise| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (gain * (0.8 * contrastVariance) / groupCount) * |residualVector x j| := by
      apply Finset.sum_le_sum
      intro j _
      convert groupErrorTerm_mean x j (hD j) using 1
      ring
    _ = gain * (0.8 * contrastVariance) * avg (fun j => |residualVector x j|) := by
      rw [← Finset.mul_sum]
      unfold avg
      ring
    _ ≤ gain * (0.8 * contrastVariance) * 1.5 :=
      mul_le_mul_of_nonneg_left ((avg_abs_cauchy _).trans hR) (mul_nonneg gain_range.1 hv)
    _ ≤ biasBound := by
      unfold biasBound
      calc
        _ = gain * ((0.8 * contrastVariance) * 1.5) := by ring
        _ ≤ 0.42 * ((0.8 * contrastVariance) * 1.5) :=
          mul_le_mul_of_nonneg_right gain_range.2.le (mul_nonneg hv (by norm_num))
        _ = _ := by ring

private theorem groupError_variance (x : Sample) (hR : rms (residualVector x) ≤ 1.5) :
    (∑ j, variance (groupErrorTerm x j) unitNoise) ≤
      0.42^2 * 1.5^2 * contrastVariance / groupCount := by
  have hs : gain ^ 2 * rms (residualVector x)^2 ≤ (0.42 : ℝ)^2 * (1.5 : ℝ)^2 :=
    mul_le_mul (pow_le_pow_left₀ gain_range.1 gain_range.2.le 2)
      (pow_le_pow_left₀ (rms_nonneg _) hR 2) (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ∑ j, (gain / groupCount)^2 * contrastVariance * residualVector x j ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      convert groupErrorTerm_variance x j using 1
      ring
    _ = gain^2 * rms (residualVector x)^2 * contrastVariance / groupCount := by
      rw [← Finset.mul_sum, rms_sq]
      unfold avg
      field_simp [groupCount_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) groupCount_pos.le

/-- Conditional on the original sample, only the independent contrast-coin variance
    is averaged by the number of groups. The mean Taylor term is retained. -/
theorem group_stage_mse (x : Sample) (μ : ℝ)
    (hD : ∀ j, signedGroupContrast x j ∈ Icc (-contrastHalfRange) contrastHalfRange)
    (hR : rms (residualVector x) ≤ 1.5) :
    Integrable (fun u => groupStage x μ u ^ 2) groupCoinLaw ∧
      (∫ u, groupStage x μ u ^ 2 ∂groupCoinLaw) ≤
        (ideal x - μ)^2 + 2 * |ideal x - μ| * biasBound + biasBound^2 +
          0.42^2 * 1.5^2 * contrastVariance / groupCount := by
  obtain ⟨hi, hsecond⟩ := independent_sum_second (ideal x - μ) (groupErrorTerm x)
    (groupErrorTerm_meas x) (groupErrorTerm_lp x)
  refine ⟨hi.integrable_sq, ?_⟩
  unfold groupStage
  rw [hsecond]
  let d := ideal x - μ
  let m := ∑ j, ∫ u, groupErrorTerm x j u ∂unitNoise
  have hb : |m| ≤ biasBound := groupError_mean x hD hR
  have hv := groupError_variance x hR
  have hmul : d * m ≤ |d| * biasBound :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  have hs : m^2 ≤ biasBound^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  change (d + m)^2 + _ ≤ d^2 + 2 * |d| * biasBound + biasBound^2 + _
  nlinarith only [hmul, hs, hv]

end
end V8.RealModel.Readout12
