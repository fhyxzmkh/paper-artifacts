import V8Math.CapFixedBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {α Ω Ω' : Type} [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure α}

theorem projectedDensity_unique [IsProbabilityMeasure P] {T : α → Ω} {L M : Ω → ℝ}
    (hL : ProjectedDensity T Q P L) (hM : ProjectedDensity T Q P M) :
    L =ᵐ[P] M := by
  have he := (withDensity_eq_iff_of_sigmaFinite hL.1.ennreal_ofReal.aemeasurable
    hM.1.ennreal_ofReal.aemeasurable).mp (hL.2.2.symm.trans hM.2.2)
  filter_upwards [he] with z hz
  have hh := congrArg ENNReal.toReal hz
  simpa only [ENNReal.toReal_ofReal (hL.2.1 z),ENNReal.toReal_ofReal (hM.2.1 z)] using hh

theorem projectedDensity_transfer {T : α → Ω} {L : Ω → ℝ} {P' : Measure Ω'}
    (ht : Measurable T) (hL : ProjectedDensity T Q P L)
    (e : Ω ≃ᵐ Ω') (he : MeasurePreserving e P P') :
    ProjectedDensity (e ∘ T) Q P' (L ∘ e.symm) := by
  have hm := hL.1.comp e.symm.measurable
  refine ⟨hm,fun _ => hL.2.1 _,?_⟩
  rw [← Measure.map_map e.measurable ht,hL.2.2]
  ext s hs
  rw [Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator hs,← he.lintegral_comp
      (hm.ennreal_ofReal.indicator hs),← lintegral_indicator (e.measurable hs)]
  apply lintegral_congr
  intro z
  by_cases hz : e z ∈ s <;> simp [Set.indicator,hz]

theorem projectedDensity_fst [IsProbabilityMeasure P] {T : α → Ω × ℝ} {L : Ω × ℝ → ℝ}
    (ht : Measurable T) (hL : ProjectedDensity T Q (P.prod standardG) L)
    (hi : MemLp L 2 (P.prod standardG)) :
    ProjectedDensity (Prod.fst ∘ T) Q P (marginalL L) := by
  have hm : Measurable (marginalL L) :=
    (hL.1.stronglyMeasurable.integral_prod_right' (ν := standardG)).measurable
  refine ⟨hm,fun z => integral_nonneg (fun _ => hL.2.1 _),?_⟩
  rw [← Measure.map_map measurable_fst ht,hL.2.2]
  ext s hs
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs,← lintegral_indicator hs,← lintegral_indicator (measurable_fst hs),
    lintegral_prod _ (hL.1.ennreal_ofReal.indicator (measurable_fst hs)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [(hi.integrable (by norm_num : (1:ENNReal) ≤ 2)).prod_right_ae] with z hz
  by_cases h : z ∈ s
  · simp only [Set.indicator,Set.mem_preimage,h,↓reduceIte,marginalL]
    exact (ofReal_integral_eq_lintegral_ofReal hz (ae_of_all _ fun _ => hL.2.1 _)).symm
  · simp [Set.indicator,h]

end
end V8.RealModel
