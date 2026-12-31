import V8Math.GainEstimate
import V8Math.FixedPairRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k j N m : ℕ} {ε q I D μ : ℝ} {P : Measure ℝ}

theorem GainRule.loss_transfer (d : GainRule) (seed : QuerySeed) (hn : 0 < (n:ℝ))
    (hε : ε ∈ Ioc (0:ℝ) 1) (hμ : μ ∈ Icc (-1:ℝ) 1) (hP : InBand μ ε P)
    {U : ℝ} (md : Measurable (d.error (n := n) (k := k) (j := j) ε))
    (hu : ∀ h, BandShape h →
      Integrable (fun x => d.error ε x^2) (gainInputLaw n k j ε h) ∧
      (∫ x, d.error ε x^2 ∂gainInputLaw n k j ε h) ≤ U) :
    (∫ z, (planOutput (d.plan n k j ε seed.space) z-μ)^2 ∂planLaw (GainSite n k j) seed P)
      ≤ (capBiasUnit*ε)^2*U := by
  let _ := hP.1
  obtain ⟨h,hh,hm⟩ := hP.center_shape hε.1 hε.2
  let _ := hh.prob ⟨hε.1.le,hε.2⟩
  obtain ⟨hi,hb⟩ := hu h hh
  have hp : MeasurePreserving (fun z : seed.space × (GainSite n k j → ℝ) => gainInputs μ z.2)
      (planLaw (GainSite n k j) seed P) (gainInputLaw n k j ε h) :=
    (gainInputs_law hm n k j).comp (measurePreserving_snd (μ := seed.law))
  have hj : Integrable (fun z => d.error ε (gainInputs μ z.2)^2)
      (planLaw (GainSite n k j) seed P) := hp.integrable_comp_of_integrable hi
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rw [preserved_integral hp (md.pow_const (2:ℕ)),← integral_const_mul]
  apply integral_mono (planLoss_integrable seed _ hμ _) (hj.const_mul _)
  rintro ⟨s,y⟩
  dsimp only
  rw [d.output hn hε.1 μ]
  exact (clipLocation_sq hμ _).trans_eq (by rw [add_sub_cancel_left,mul_pow])

theorem gain_plan_risk (seed : QuerySeed) (hp : GainRegime n ε)
    (a : GainAllocation ε k j q I D) (hμ : μ ∈ Icc (-1:ℝ) 1) (hP : InBand μ ε P) :
    (∫ z, (planOutput (signRule.plan n k j ε seed.space) z-μ)^2 ∂planLaw (GainSite n k j) seed P)
      ≤ (capBiasUnit*ε)^2*gainUpper n ε q I D := by
  apply signRule.loss_transfer seed hp.npos ⟨hp.pos,hp.unit.2⟩ hμ hP
  · rw [funext (signRule_error ε)]
    exact gainTotalError_meas _
  · intro h hh
    simp_rw [signRule_error]
    exact gain_input_risk hp hh a

end
end V8.RealModel
