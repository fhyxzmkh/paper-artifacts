import V8Math.SignBase

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem InBand.translate {μ ε : ℝ} {p : Measure ℝ} (hp : InBand μ ε p) (a : ℝ) :
    InBand (μ+a) ε (p.map (fun y => y+a)) := by
  have ha : Measurable (fun y : ℝ => y+a) := measurable_id.add_const _
  let _ : IsProbabilityMeasure p := hp.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr hp.1,?_⟩
  obtain ⟨_,w,mw,hw,he⟩ := hp
  have hm : Measurable (fun y => w (y-a)) := mw.comp (measurable_id.sub_const a)
  refine ⟨_,hm,?_,?_⟩
  · rw [← gaussianReal_map_add_const,ae_map_iff ha.aemeasurable (hm measurableSet_Icc)]
    simpa using hw
  · ext s hs
    rw [he,Measure.map_apply ha hs,withDensity_apply _ (ha hs),← gaussianReal_map_add_const,
      withDensity_apply _ hs,← lintegral_indicator hs,
      lintegral_map (hm.ennreal_ofReal.indicator hs) ha,← lintegral_indicator (ha hs)]
    apply lintegral_congr
    intro y
    by_cases hy : y+a ∈ s <;> simp [Set.indicator,Set.mem_preimage,hy]

theorem signBase_expectation {t : ℝ} (ht : |t| ≤ 1) {f : ℝ → ℝ}
    (hi : Integrable f standardG) :
    (∫ y, f y ∂signBase t) = (∫ y, f y ∂standardG) - t * ∫ y, f y*signStep y ∂standardG := by
  have hs := hi.mul_bdd signStep_meas.aestronglyMeasurable
    (ae_of_all _ (fun y => show ‖signStep y‖ ≤ 1 by
      rw [Real.norm_eq_abs]; exact signStep_bound y))
  rw [signBase, integral_withDensity_eq_integral_toReal_smul
    (signWeight_meas t).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul, ← integral_sub hi (hs.const_mul t)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  rw [ENNReal.toReal_ofReal (signWeight_nonneg ht y),smul_eq_mul,signWeight]
  ring

theorem signBase_mean {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, y ∂signBase t) = -(t*capBiasUnit) := by
  rw [signBase_expectation ht (standardG_memLp.integrable (by norm_num)),
    integral_id_gaussianReal,signStep_first,zero_sub]

theorem signBase_second {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, y^2 ∂signBase t) = 1 := by
  rw [signBase_expectation ht standardG_memLp.integrable_sq,
    standardG_second,signStep_second,mul_zero,sub_zero]

theorem signBase_memLp {t : ℝ} (ht : |t| ≤ 1) :
    MemLp (fun y : ℝ => y) 2 (signBase t) := by
  apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
  by_contra hn
  change ¬Integrable (fun x : ℝ => x^2) (signBase t) at hn
  have he := signBase_second ht
  rw [integral_undef hn] at he
  norm_num at he

/-- The two centered report laws in the common prior have t = ±ε. -/
def signSignal (t : ℝ) := (signBase t).map (fun y => y+t*capBiasUnit)

def signReport (t z : ℝ) := (signSignal t).map (fun y => y+z/10)

theorem signSignal_inBand {t ε : ℝ} (ht : |t| ≤ ε) (he : ε ≤ 1) :
    InBand (t*capBiasUnit) ε (signSignal t) := by
  simpa [signSignal] using (signBase_inBand ht he).translate (t*capBiasUnit)

theorem signReport_inBand {t ε : ℝ} (ht : |t| ≤ ε) (he : ε ≤ 1) (z : ℝ) :
    InBand (priorLocation (t*capBiasUnit) z) ε (signReport t z) := by
  rw [priorLocation,add_comm]
  exact (signSignal_inBand ht he).translate (z/10)

theorem signSignal_mean {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, y ∂signSignal t) = 0 := by
  let _ := signBase_prob ht
  have hi := (signBase_memLp ht).integrable (by norm_num)
  rw [signSignal,integral_map (φ := fun y : ℝ => y+t*capBiasUnit) (f := fun y => y)
    (by fun_prop) (by fun_prop),integral_add hi (integrable_const _),
    signBase_mean ht,integral_const,probReal_univ,one_smul,neg_add_cancel]

theorem signSignal_second {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, y^2 ∂signSignal t) = 1 - (t*capBiasUnit)^2 := by
  let _ := signBase_prob ht
  have hi := signBase_memLp ht
  have h2 := (hi.integrable (by norm_num)).const_mul (2*(t*capBiasUnit))
  rw [signSignal,integral_map (φ := fun y : ℝ => y+t*capBiasUnit) (f := fun y => y^2)
    (by fun_prop) (by fun_prop)]
  have e (y : ℝ) : (y+t*capBiasUnit)^2 = y^2 + 2*(t*capBiasUnit)*y + (t*capBiasUnit)^2 := by ring
  simp_rw [e]
  have hs : Integrable (fun y : ℝ => y^2 + 2*(t*capBiasUnit)*y) (signBase t) :=
    hi.integrable_sq.add h2
  rw [integral_add hs (integrable_const _),
    integral_add hi.integrable_sq h2,integral_const_mul,signBase_second ht,signBase_mean ht,
    integral_const,probReal_univ,one_smul]
  ring

end
end V8.RealModel
