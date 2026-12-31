import V8Math.RampEntropy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ε d : ℝ}

theorem millSignal_log (he : ε ∈ Icc (0:ℝ) (1/2)) (d : ℝ) :
    Integrable (fun x => log (millDensity ε d x)) (millSignal ε d) ∧
    (∫ x, log (millDensity ε d x) ∂millSignal ε d) =
      (∫ z, rampEnergy ε d z ∂standardG) - (ε*millBeta d)^2/2 := by
  have h₁ : ε ∈ Icc (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  have ht := millTilt_shape d
  have hs := millSignal_band h₁ d
  let _ := hs.1
  let a := ε*millBeta d
  let w := shapeWeight ε (millTilt d)
  have hw (z : ℝ) : 0 < w z := lt_of_lt_of_le (by linarith [he.2] : 0 < 1-ε) (ht.range he.1 z).1
  have mw : Measurable w := ht.weightMeas ε
  have h (x : ℝ) : log (millDensity ε d x) = a*x-a^2/2 + log (w (x-a)) := by
    change log (exp (a*x-a^2/2) * w (x-a)) = _
    rw [Real.log_mul (exp_pos _).ne' (hw _).ne',log_exp]
  have hi : Integrable (fun x => log (w (x-a))) (millSignal ε d) :=
    ((millTilt_log he d).comp (fun x => x-a)).integrable (mw.log.comp (measurable_id'.sub_const a))
  have hj : Integrable (fun x => a*x) (millSignal ε d) :=
    ((hs.second h₁.2).integrable (by norm_num)).const_mul _
  have hk : Integrable (fun x => a*x-a^2/2) (millSignal ε d) := hj.sub (integrable_const _)
  have hg : (∫ x, log (w (x-a)) ∂millSignal ε d) = ∫ z, rampEnergy ε d z ∂standardG := by
    rw [millSignal,integral_map (φ := fun z => z+a) (f := fun x => log (w (x-a)))
      (by fun_prop) (mw.log.comp (measurable_id'.sub_const a)).aestronglyMeasurable]
    simp_rw [add_sub_cancel_right]
    exact ht.integral h₁ (fun x => log (w x))
  simp_rw [h]
  refine ⟨hk.add hi,?_⟩
  rw [integral_add hk hi,hg,integral_sub hj (integrable_const _),integral_const_mul,
    millSignal_mean h₁,integral_const,probReal_univ,one_smul]
  unfold a
  ring

open InformationTheory

theorem millSignal_KL (he : ε ∈ Icc (0:ℝ) (1/2)) (d : ℝ) :
    let A := (∫ z, rampEnergy ε d z ∂standardG) - (ε*millBeta d)^2/2
    klDiv (millSignal ε d) standardG = ENNReal.ofReal A ∧ 0 ≤ A := by
  have h₁ : ε ∈ Icc (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  have hp := millSignal_band h₁ d
  let _ := hp.1
  have ha := hp.ac_standard
  obtain ⟨hm,hn,hb⟩ := millSignal_density h₁ d
  rw [Measure.map_id] at hb
  have hl : llr (millSignal ε d) standardG =ᵐ[millSignal ε d]
      (fun x => log (millDensity ε d x)) := by
    apply ha.ae_le
    rw [hb]
    filter_upwards [Measure.rnDeriv_withDensity standardG hm.ennreal_ofReal] with x hx
    rw [llr,hx,ENNReal.toReal_ofReal (hn x)]
  obtain ⟨hi,hmn⟩ := millSignal_log he d
  have hj := hi.congr hl.symm
  have hh := integral_llr_add_sub_measure_univ_nonneg ha hj
  rw [integral_congr_ae hl,hmn,probReal_univ,probReal_univ,add_sub_cancel_right] at hh
  rw [klDiv_of_ac_of_integrable ha hj,integral_congr_ae hl,hmn,probReal_univ,probReal_univ,
    add_sub_cancel_right]
  exact ⟨rfl,hh⟩

end
end V8.RealModel
