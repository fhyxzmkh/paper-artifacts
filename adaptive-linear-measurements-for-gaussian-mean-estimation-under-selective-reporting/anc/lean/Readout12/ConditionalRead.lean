import Readout12.ConditionalMoments
import Readout12.QuantizerMoments

open MeasureTheory ProbabilityTheory Real Set
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace V8.RealModel.Readout12
noncomputable section

def roundingError (r x u : ℝ) : ℝ := quantize r x u - x

theorem roundingError_meas (r : ℝ) :
    Measurable (fun v : ℝ × ℝ => roundingError r v.1 v.2) :=
  (quantize_measurable r).sub measurable_fst

theorem roundingError_lp (r x : ℝ) : MemLp (roundingError r x) 2 unitNoise := by
  have hq : Measurable (quantize r x) :=
    (decode_measurable r).comp (encode_at_measurable r x)
  have hm : Measurable (roundingError r x) := hq.sub_const x
  have hi : Integrable (fun u => (roundingError r x u)^2) unitNoise :=
    quantize_map_integrable r x (fun z => (z-x)^2)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi

/-- The raw input and the error coefficient may both depend on the earlier transcript. -/
theorem conditional_read_mse {X : Type} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {f x c : X → ℝ} {r C : ℝ}
    (mf : Measurable f) (mx : Measurable x) (mc : Measurable c)
    (hf : Integrable (fun z => f z^2) P) (hr : 0 < r) (hC : 0 ≤ C)
    (hx : ∀ z, x z ∈ Icc (-r) r) (hc : ∀ z, |c z| ≤ C) :
    Integrable (fun p => (f p.1 + c p.1 * roundingError r (x p.1) p.2)^2) (P.prod unitNoise) ∧
      (∫ p, (f p.1 + c p.1 * roundingError r (x p.1) p.2)^2 ∂P.prod unitNoise) ≤
        (∫ z, f z^2 ∂P) + C^2 * (r/4095)^2 := by
  let noise : X × ℝ → ℝ := fun p => c p.1 * roundingError r (x p.1) p.2
  have mx' : Measurable (fun p : X × ℝ => x p.1) := mx.comp measurable_fst
  have mc' : Measurable (fun p : X × ℝ => c p.1) := mc.comp measurable_fst
  have mp : Measurable (fun p : X × ℝ => (x p.1, p.2)) := mx'.prodMk measurable_snd
  have mq := (roundingError_meas r).comp mp
  have mn : Measurable noise := mc'.mul mq
  refine conditional_add_fresh_noise (z := noise) mf mn hf ?_ ?_ ?_
  · intro z
    exact (roundingError_lp r (x z)).const_mul (c z)
  · intro z
    change (∫ y, c z * (quantize r (x z) y - x z) ∂unitNoise) = 0
    rw [integral_const_mul, quantize_unbiased hr (hx z), mul_zero]
  · intro z
    change (∫ y, (c z * (quantize r (x z) y - x z))^2 ∂unitNoise) ≤ _
    simp only [mul_pow, integral_const_mul]
    have hm := quantize_variance_bound hr (hx z)
    have hs : c z ^ 2 ≤ C ^ 2 := by
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hC] using hc z)
    exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hs (sq_nonneg _))

end
end V8.RealModel.Readout12
