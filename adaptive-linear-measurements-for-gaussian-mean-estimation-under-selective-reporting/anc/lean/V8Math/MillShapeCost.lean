import V8Math.MillOmission
import V8Math.ReplaceOne

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f h : ℝ → ℝ} {L : ℝ}

theorem mill_shape_first (hh : BandShape h) (mf : Measurable f)
    (hf : ∀ x, |f x-f 0| ≤ L*|x|) :
    |(∫ x, f x ∂shapeLaw 0.012 h) - (∫ x, f x ∂shapeLaw 0.012 signStep)| ≤
      0.012*(L*(capBiasUnit*(1-shapeBias h))) := by
  have he := shape_step hh mill_band (by norm_num) mf (b := 0) (a := L) le_rfl
    (fun x => by simpa using hf x)
  simpa only [stepCost,zero_mul,add_zero] using he

theorem mill_contrast_bound (hh : BandShape h) (hL : 0 ≤ L)
    (hf : ∀ x, |x| ≤ 10 → |f x-f 0| ≤ L*|x|) (hg : ∀ x, |f x| ≤ (|x|+6)^2) (x : ℝ) :
    |(f x-f 0)*(h x-signStep x)| ≤ L*(|x| * |h x-signStep x|)+2*millOmitted x := by
  rw [abs_mul]
  by_cases hx : |x| ≤ 10
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (millOmitted_nonneg _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf x hx) (abs_nonneg _)
  apply le_add_of_nonneg_of_le (by positivity)
  rw [millOmitted,indicator_of_mem (show x ∈ {y : ℝ | 10 < |y|} from lt_of_not_ge hx),mul_comm 2]
  have h₀ := hg 0
  rw [abs_zero] at h₀
  exact mul_le_mul ((abs_sub _ _).trans (by linarith only [hg x,h₀]))
    ((abs_sub _ _).trans (by linarith only [hh.bound x,signStep_bound x])) (abs_nonneg _) (by positivity)

theorem mill_shape_second (hh : BandShape h) (mf : Measurable f) (hL : 0 ≤ L)
    (hf : ∀ x, |x| ≤ 10 → |f x-f 0| ≤ L*|x|) (hg : ∀ x, |f x| ≤ (|x|+6)^2) :
    |(∫ x, f x ∂shapeLaw 0.012 h) - (∫ x, f x ∂shapeLaw 0.012 signStep)| ≤
      0.012*(L*(capBiasUnit*(1-shapeBias h))+2*(1/10^17)) := by
  have hi : MemLp (fun x => |x|+6) 2 standardG := standardG_memLp.abs.add (memLp_const _)
  have hj := hi.integrable_sq.mono' mf.aestronglyMeasurable (ae_of_all _ hg)
  have hk := hh.delta_weight.mul_integrable hh.delta_meas std_fourLp.integrable.abs
  have hm : MeanCeiling standardG (fun x => |x| * |h x-signStep x|) (capBiasUnit*(1-shapeBias h)) :=
    ⟨hk,hh.delta_first.le⟩
  have hu := (hm.scale hL).add (mill_omitted.scale (by norm_num : (0:ℝ) ≤ 2))
  have he := (hh.uniform.sub sign_shape.uniform).mul_integrable (hh.meas.sub signStep_meas)
    (hj.sub' (integrable_const (f 0)))
  rw [shape_contrast hh mill_band hj,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.012)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    ((integral_mono he.abs hu.int (mill_contrast_bound hh hL hf hg)).trans hu.bound)) (by norm_num)

end
end V8.RealModel
