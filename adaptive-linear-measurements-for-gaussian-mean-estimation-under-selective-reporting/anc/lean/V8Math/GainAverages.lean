import V8Math.GainMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem gain_average (hp : GainRegime n ε) (hh : BandShape h) {f : ℝ → ℝ} {I : ℝ}
    (mf : Measurable f) (hf : ∀ t, 0 ≤ f t) (hu : ∀ t, f t ≤ (1+ε)^3*(I+100*t^2)) :
    Integrable (fun y => f (gainPilot n y)) (pilotLaw n ε h) ∧
    (∫ y, f (gainPilot n y) ∂pilotLaw n ε h) ≤ (1+ε)^3*(I+100*ε^2) := by
  let _ := hh.prob hp.unit
  have ht := (gainPilot_bound hp hh).second.lp.integrable_sq
  have hi : Integrable (fun y => I+100*gainPilot n y^2) (pilotLaw n ε h) :=
    (integrable_const _).add (ht.const_mul _)
  have hj := hi.const_mul ((1+ε)^3)
  have hk : Integrable (fun y => f (gainPilot n y)) (pilotLaw n ε h) := by
    apply hj.mono' (mf.comp (gainPilot_meas n)).aestronglyMeasurable
    filter_upwards with y
    rw [Function.comp_apply,Real.norm_of_nonneg (hf _)]
    exact hu _
  refine ⟨hk,(integral_mono hk hj (fun _ => hu _)).trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) (ht.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul]
  have := hp.pos
  exact mul_le_mul_of_nonneg_left (by linarith [gainPilot_second hp hh]) (by positivity)

theorem gain_second_average (hp : GainRegime n ε) (hh : BandShape h) :
    Integrable (fun y => gainSecond ε h (gainPilot n y)) (pilotLaw n ε h) ∧
    (∫ y, gainSecond ε h (gainPilot n y) ∂pilotLaw n ε h) ≤
      (1+ε)^3*(gainInfo+100*ε^2) :=
  gain_average hp hh (gainSecond_meas hh hp.unit)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (gainSecond_le hh hp.unit)

theorem single_second_average (hp : GainRegime n ε) (hh : BandShape h) :
    Integrable (fun y => singleSecond ε h (gainPilot n y)) (pilotLaw n ε h) ∧
    (∫ y, singleSecond ε h (gainPilot n y) ∂pilotLaw n ε h) ≤
      (1+ε)^3*(signVariance+100*ε^2) :=
  gain_average hp hh (singleSecond_meas hh hp.unit)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (singleSecond_le hh hp.pos.le)

end
end V8.RealModel
