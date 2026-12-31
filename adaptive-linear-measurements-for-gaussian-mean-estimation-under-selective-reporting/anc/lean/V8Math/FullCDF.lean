import V8Math.BandEquivalence
import V8Math.WitnessMoments
import Mathlib.Probability.CDF

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure FullCDF (P : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure P
  cont : Continuous (cdf P)
  strict : StrictMono (cdf P)

theorem fullCDF_of_equiv {P : Measure ℝ} [IsProbabilityMeasure P]
    (ha : P ≪ volume) (hb : volume ≪ P) : FullCDF P := by
  refine ⟨inferInstance,continuous_iff_continuousAt.mpr (fun x => ?_),?_⟩
  · rw [(cdf P).mono.continuousAt_iff_leftLim_eq_rightLim,(cdf P).rightLim_eq]
    have h : (cdf P).measure {x} = 0 := by rw [measure_cdf];exact ha (measure_singleton _)
    rw [StieltjesFunction.measure_singleton,ENNReal.ofReal_eq_zero,sub_nonpos] at h
    exact le_antisymm ((cdf P).mono.leftLim_le le_rfl) h
  · intro x y h
    have hp : 0 < (volume : Measure ℝ) (Ioc x y) := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)
    have hh : 0 < (cdf P).measure (Ioc x y) := by
      rw [measure_cdf]
      exact pos_iff_ne_zero.mpr (fun hz => hp.ne' (hb hz))
    rwa [StieltjesFunction.measure_Ioc,ENNReal.ofReal_pos,sub_pos] at hh

theorem gaussian_ac_right (μ : ℝ) {v : NNReal} (hv : 0 < v) :
    volume ≪ gaussianReal μ v := by
  rw [gaussianReal_of_var_ne_zero _ hv.ne']
  exact withDensity_absolutelyContinuous' (measurable_gaussianPDF _ _).aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos _ _ x hv.ne')).ne')

theorem gaussian_full (μ : ℝ) {v : NNReal} (hv : 0 < v) : FullCDF (gaussianReal μ v) :=
  fullCDF_of_equiv (gaussianReal_absolutelyContinuous _ hv.ne') (gaussian_ac_right _ hv)

theorem InBand.full {P : Measure ℝ} {μ ε : ℝ} (hp : InBand μ ε P) (he : ε < 1) :
    FullCDF P := by
  let _ := hp.1
  exact fullCDF_of_equiv (hp.ac_standard.trans (gaussianReal_absolutelyContinuous _ one_ne_zero))
    ((gaussian_ac_right _ zero_lt_one).trans (hp.standard_ac he))

namespace FullCDF

variable {P : Measure ℝ}

theorem inside (h : FullCDF P) (x : ℝ) : cdf P x ∈ Ioo (0:ℝ) 1 :=
  ⟨(cdf_nonneg P (x-1)).trans_lt (h.strict (by linarith)),
    (h.strict (show x < x+1 by linarith)).trans_le (cdf_le_one _ _)⟩

theorem exists_inverse (h : FullCDF P) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ x : ℝ, cdf P x = u := by
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot P).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop P).eventually (lt_mem_nhds hu.2)).exists
  exact intermediate_value_univ a b h.cont (show u ∈ Icc _ _ from ⟨le_of_lt ha,le_of_lt hb⟩)

theorem tail (h : FullCDF P) (x : ℝ) : P.real (Ioi x) = 1 - cdf P x := by
  let _ := h.prob
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,cdf_eq_real]

end FullCDF

end
end V8.RealModel
