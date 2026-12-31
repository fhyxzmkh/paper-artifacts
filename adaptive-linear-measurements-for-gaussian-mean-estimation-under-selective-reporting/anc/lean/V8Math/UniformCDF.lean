import V8Math.FullCDF
import V8Math.PairExpansion
import V8Math.UniformMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem unitSegment_coin : unitSegment = uniformCoin :=
  Measure.restrict_congr_set Ico_ae_eq_Icc.symm

theorem unitSegment_left {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    unitSegment (Iic u) = ENNReal.ofReal u := by
  have h : Iic u ∩ Icc 0 1 = Icc 0 u := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    have := hu.2
    grind
  rw [unitSegment,Measure.restrict_apply measurableSet_Iic,h,Real.volume_Icc,sub_zero]

theorem unitSegment_preserving {P : Measure ℝ} [IsProbabilityMeasure P] {f : ℝ → ℝ}
    (mf : Measurable f) (hf : ∀ᵐ x ∂P, f x ∈ Icc (0:ℝ) 1)
    (h : ∀ u ∈ Ico (0:ℝ) 1, P (f ⁻¹' Iic u) = ENNReal.ofReal u) :
    MeasurePreserving f P unitSegment := by
  let _ := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure P)
  refine ⟨mf,Measure.ext_of_Iic _ _ (fun u => ?_)⟩
  rw [Measure.map_apply mf measurableSet_Iic]
  rcases lt_or_ge u 0 with hl|hl
  · have he : f ⁻¹' Iic u =ᵐ[P] ∅ := by
      filter_upwards [hf] with x hx
      simp [show ¬ f x ≤ u by linarith [hx.1]]
    have ht : Iic u =ᵐ[unitSegment] ∅ := by
      filter_upwards [segment_mem] with x hx
      simp [show ¬ x ≤ u by linarith [hx.1]]
    rw [measure_congr he,measure_congr ht,measure_empty,measure_empty]
  rcases lt_or_ge u 1 with hu|hu
  · rw [h u ⟨hl,hu⟩,unitSegment_left ⟨hl,hu.le⟩]
  · have he : f ⁻¹' Iic u =ᵐ[P] univ := by
      filter_upwards [hf] with x hx
      simp [hx.2.trans hu]
    have ht : Iic u =ᵐ[unitSegment] univ := by
      filter_upwards [segment_mem] with x hx
      simp [hx.2.trans hu]
    rw [measure_congr he,measure_congr ht,measure_univ,measure_univ]

theorem FullCDF.uniform {P : Measure ℝ} (hp : FullCDF P) :
    MeasurePreserving (cdf P) P unitSegment := by
  let _ := hp.prob
  apply unitSegment_preserving hp.cont.measurable
    (ae_of_all _ fun x => Ioo_subset_Icc_self (hp.inside x))
  intro u hu
  rcases hu.1.eq_or_lt with h|h
  · have he : cdf P ⁻¹' Iic u = ∅ := by
      ext x
      simp [show ¬ cdf P x ≤ u by linarith [(hp.inside x).1]]
    rw [he,← h,measure_empty,ENNReal.ofReal_zero]
  · obtain ⟨x,hx⟩ := hp.exists_inverse ⟨h,hu.2⟩
    have he : cdf P ⁻¹' Iic u = Iic x := by
      ext y
      rw [mem_preimage,mem_Iic,mem_Iic,← hx,hp.strict.le_iff_le]
    rw [he,← hx,ofReal_cdf]

end
end V8.RealModel
