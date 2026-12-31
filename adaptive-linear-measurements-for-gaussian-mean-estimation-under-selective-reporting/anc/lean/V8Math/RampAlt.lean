import V8Math.RampLog

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {ε d : ℝ}

theorem mill_entropy (he : ε ∈ Ioc (0:ℝ) (1/2)) (hd : d ∈ Ioc (0:ℝ) 0.021) :
    klDiv (millSignal ε d) standardG ≤ ENNReal.ofReal (millY ε d/2) ∧ 0 ≤ millY ε d := by
  have hl : ε ∈ Icc (0:ℝ) (1/2) := ⟨he.1.le,he.2⟩
  obtain ⟨hk,hz⟩ := millSignal_KL hl d
  have h := ramp_energy_bound hl hd.1
  have hu := mill_shift_range hd he.1
  have h₂ := pow_le_pow_left₀ hu.1.le hu.2.1 2
  rw [hk]
  unfold millY
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith only [h,h₂]),by linarith only [h,h₂,hz]⟩

theorem mill_alt (he : ε ∈ Ioc (0:ℝ) (1/2)) (hd : d ∈ Ioc (0:ℝ) 0.021) :
    CenterAlt (millSignal ε d) (ε*millBeta d) (millY ε d/2) := by
  have h₁ : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,by linarith [he.2]⟩
  exact ⟨(millSignal_band h₁ d).second h₁.2,millSignal_mean h₁ d,millSignal_second h₁ d,
    (mill_entropy he hd).1⟩

theorem CenterAlt.reflect {P : Measure ℝ} [IsProbabilityMeasure P] {u η : ℝ}
    (hp : CenterAlt P u η) : CenterAlt (P.map (fun x => -x)) u η := by
  have hm : Measurable (fun x : ℝ => -x) := measurable_neg
  have hs : (∫ x, x^2 ∂P.map (fun y => -y)) = 1-u^2 := by
    rw [integral_map hm.aemeasurable (f := fun x => x^2) (by fun_prop)]
    simp_rw [neg_sq,hp.second]
  refine ⟨?_,reflect_center hp.mean,hs,(reflect_KL 1).trans hp.entropy⟩
  exact (memLp_map_measure_iff (by fun_prop) hm.aemeasurable).mpr hp.lp.neg

theorem mill_reflected (he : ε ∈ Icc (0:ℝ) 1) (d : ℝ) :
    (millSignal ε d).map (fun x => -x) =
      (shapeLaw ε (millRamp d)).map (fun z => z-ε*millBeta d) := by
  have hn : reflectShape (millTilt d) = millRamp d := by
    ext z
    simp [reflectShape,millTilt,millRamp_odd]
  have hr := (shapeLaw_reflect (millTilt_shape d) he).map_eq
  rw [hn] at hr
  rw [millSignal,← hr,Measure.map_map measurable_neg (measurable_id'.add_const _),
    Measure.map_map (measurable_id'.sub_const _) (MeasurableEquiv.neg ℝ).measurable]
  congr 1
  funext z
  change -(z+ε*millBeta d) = -z-ε*millBeta d
  ring

end
end V8.RealModel
