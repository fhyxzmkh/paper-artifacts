import V8Math.GainUniform

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainDelta := 1/3-capBiasUnit^2+2*capBiasUnit^3/3
def gainInfo := 2*signVariance+gainDelta
def gainChoice := {x : ℝ | signVariance < splitGain x}

theorem gainChoice_eq : gainChoice = (fun y => |pairQ y|) ⁻¹' Iio capBiasUnit := by
  ext x
  exact splitGain_event x

theorem gainChoice_meas : MeasurableSet gainChoice := by
  rw [gainChoice_eq]
  exact absolute_pairQ_uniform.measurable measurableSet_Iio

theorem gainChoice_prob : standardG.real gainChoice = capBiasUnit := by
  rw [gainChoice_eq,Measure.real_def,← Measure.map_apply absolute_pairQ_uniform.measurable
    measurableSet_Iio,absolute_pairQ_uniform.map_eq,unitSegment,
    Measure.restrict_apply measurableSet_Iio]
  have he : Iio capBiasUnit ∩ Icc (0:ℝ) 1 = Ico 0 capBiasUnit := by
    ext x
    simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]
    have := biasUnit_bounds.2.2.2
    grind
  rw [he,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal biasUnit_pos.le]

theorem integrated_delta :
    (∫ u, max (u^2-capBiasUnit^2) 0 ∂unitSegment) = gainDelta := by
  have hu := biasUnit_bounds.2.2.2
  have ht : (fun u => max (u^2-capBiasUnit^2) 0) =ᵐ[unitSegment]
      (Ioi capBiasUnit).indicator (fun u => u^2-capBiasUnit^2) := by
    filter_upwards [segment_mem] with u h
    rcases le_or_gt u capBiasUnit with h₁|h₁
    · rw [indicator_of_notMem (show u ∉ Ioi capBiasUnit from not_lt.mpr h₁)]
      exact max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ h.1 h₁ 2))
    · rw [indicator_of_mem (mem_Ioi.mpr h₁)]
      exact max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ biasUnit_pos.le h₁.le 2))
  have he : Ioi capBiasUnit ∩ Icc (0:ℝ) 1 = Ioc capBiasUnit 1 := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]
    have := biasUnit_pos
    grind
  rw [integral_congr_ae ht,integral_indicator measurableSet_Ioi,unitSegment,
    Measure.restrict_restrict measurableSet_Ioi,he,← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _)
      intervalIntegrable_const,integral_pow,intervalIntegral.integral_const,smul_eq_mul,gainDelta]
  norm_num
  ring

theorem gainDelta_identity :
    (∫ x, max (signVariance-splitGain x) 0 ∂standardG) = gainDelta := by
  have hm : Measurable (fun u : ℝ => max (u^2-capBiasUnit^2) 0) := by fun_prop
  rw [← integrated_delta,preserved_integral absolute_pairQ_uniform hm]
  simp_rw [splitGain_formula,signVariance,sub_sub_sub_cancel_left]

theorem gainDelta_bounds : 0.0353 < gainDelta ∧ gainDelta < 0.0354 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := biasUnit_bounds
  have hu : capBiasUnit ≤ 0.79789 := le_of_sq_le_sq (by linarith) (by norm_num)
  have lo := pow_le_pow_left₀ (by norm_num) h₃ 3
  have hi := pow_le_pow_left₀ biasUnit_pos.le hu 3
  unfold gainDelta
  constructor <;> linarith

end
end V8.RealModel
