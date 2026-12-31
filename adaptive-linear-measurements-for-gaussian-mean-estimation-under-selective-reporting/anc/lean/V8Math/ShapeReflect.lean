import V8Math.RiskFine

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def reflectShape (h : ℝ → ℝ) (x : ℝ) := h (-x)

variable {h : ℝ → ℝ} {ε : ℝ} {n : ℕ}

theorem BandShape.reflect (hh : BandShape h) : BandShape (reflectShape h) :=
  ⟨hh.meas.comp measurable_neg,fun _ => hh.bound _,
    (standardG_neg_preserve.integral_comp' h).trans hh.zero⟩

theorem shapeBias_reflect (h : ℝ → ℝ) : shapeBias (reflectShape h) = -shapeBias h := by
  have hv := standardG_neg_preserve.integral_comp' (fun x => x*h x)
  change (∫ x, -x*h (-x) ∂standardG) = _ at hv
  simp only [neg_mul,integral_neg] at hv
  unfold shapeBias reflectShape
  rw [← hv,neg_div,neg_neg]

theorem shapeLaw_reflect (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (MeasurableEquiv.neg ℝ) (shapeLaw ε h) (shapeLaw ε (reflectShape h)) :=
  ⟨measurable_neg,(projectedDensity_transfer measurable_id (shape_density hh he)
    (MeasurableEquiv.neg ℝ) standardG_neg_preserve).2.2⟩

theorem rawPairLaw_reflect {P Q : Measure ℝ} [IsProbabilityMeasure P]
    (hp : MeasurePreserving (MeasurableEquiv.neg ℝ) P Q) :
    MeasurePreserving (MeasurableEquiv.neg ℝ) (rawPairLaw P) (rawPairLaw Q) := by
  have hm := hp.prod hp
  have he : (MeasurableEquiv.neg ℝ) ∘ rawPair =
      rawPair ∘ Prod.map (MeasurableEquiv.neg ℝ) (MeasurableEquiv.neg ℝ) := by
    funext p
    change -((p.1+p.2)/√2) = (-p.1+ -p.2)/√2
    ring
  refine ⟨measurable_neg,?_⟩
  unfold rawPairLaw mixPairLaw
  rw [Measure.map_map (MeasurableEquiv.neg ℝ).measurable rawPair_meas,
    he,← Measure.map_map rawPair_meas hm.measurable,hm.map_eq]

theorem actualGroup_reflect (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (MeasurableEquiv.neg Group3) (actualGroup ε h)
      (actualGroup ε (reflectShape h)) := by
  let _ := hh.prob he
  have hp := rawPairLaw_reflect (shapeLaw_reflect hh he)
  exact hp.prod (hp.prod hp)

theorem pilotZ_neg (n : ℕ) (ε : ℝ) (y : Fin n → ℝ) :
    pilotZ n ε (-y) = -pilotZ n ε y := by
  simp only [pilotZ,rowRead,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem goodLaw_reflect (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.neg (Fin n → ℝ)) (goodLaw n ε h)
      (goodLaw n ε (reflectShape h)) := by
  let _ := hh.prob he
  let _ := hh.reflect.prob he
  have hm : MeasurePreserving (MeasurableEquiv.neg (Fin n → ℝ)) (pilotLaw n ε h)
      (pilotLaw n ε (reflectShape h)) :=
    measurePreserving_pi (fun _ : Fin n => shapeLaw ε h) (fun _ => shapeLaw ε (reflectShape h))
      (f := fun _ => MeasurableEquiv.neg ℝ) (fun _ => shapeLaw_reflect hh he)
  have hg : (MeasurableEquiv.neg (Fin n → ℝ)) ⁻¹' pilotGood n ε (reflectShape h) =
      pilotGood n ε h := by
    ext y
    change |pilotZ n ε (-y)-shapeBias (reflectShape h)| ≤ 1.6 ↔
      |pilotZ n ε y-shapeBias h| ≤ 1.6
    rw [pilotZ_neg,shapeBias_reflect,neg_sub_neg,abs_sub_comm]
  have hv := hm.restrict_preimage (pilotGood_meas n ε (reflectShape h))
  rw [hg] at hv
  exact hv

end
end V8.RealModel
