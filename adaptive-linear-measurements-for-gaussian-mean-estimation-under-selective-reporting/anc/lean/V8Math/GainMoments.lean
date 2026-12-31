import V8Math.GainRegime

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem gainFirst_meas (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    Measurable (gainFirst ε h) := by
  let _ := hh.prob he
  exact (gainAt_joint.stronglyMeasurable.integral_prod_right' (ν := gainLaw ε h)).measurable

theorem gainSecond_meas (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    Measurable (gainSecond ε h) := by
  let _ := hh.prob he
  exact ((gainAt_joint.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
    (ν := gainLaw ε h)).measurable

theorem singleFirst_meas (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    Measurable (singleFirst ε h) := by
  let _ := hh.prob he
  exact (singleAt_joint.stronglyMeasurable.integral_prod_right' (ν := shapeLaw ε h)).measurable

theorem singleSecond_meas (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    Measurable (singleSecond ε h) := by
  let _ := hh.prob he
  exact ((singleAt_joint.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
    (ν := shapeLaw ε h)).measurable

theorem gain_mean_error (hp : GainRegime n ε) (hh : BandShape h) :
    RmsBound (pilotLaw n ε h) (fun y =>
      gainFirst ε h (gainPilot n y)-ε*gainDerivative gainF h) (50*ε^2) := by
  let _ := hh.prob hp.unit
  have he := hp.pos
  have ha := gainPilot_abs hp hh
  have hb := (gainPilot_bound hp hh).square
  have hc : RmsBound (pilotLaw n ε h) (fun _ => √gainInfo) 1 :=
    RmsBound.of_uniform probReal_univ.le measurable_const zero_le_one
      (ae_of_all _ fun _ => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]
                               exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith [gainInfo_bounds.2]⟩)
  have h1 := (hb.scale 14 (by norm_num)).add (ha.scale (42*ε) (by positivity))
  have h2 := (hc.add (ha.scale 14 (by norm_num))).scale ((3+ε)*ε^2) (by positivity)
  apply (h1.add h2).relax
    (show 14*(0.85*ε)^2+42*ε*(0.85*ε)+(3+ε)*ε^2*(1+14*(0.85*ε)) ≤ 50*ε^2 by
      have ht := mul_le_mul (show 3+ε ≤ 3.0001 by linarith [hp.upper])
        (show 1+14*(0.85*ε) ≤ 1.002 by linarith [hp.upper]) (by positivity) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ε),sq_nonneg ε]) |>.shrink
  · exact ((gainFirst_meas hh hp.unit).comp (gainPilot_meas n)).sub_const _
  · exact ae_of_all _ fun _ => gainFirst_error hh hp.unit _

theorem single_mean_error (hp : GainRegime n ε) (hh : BandShape h) :
    RmsBound (pilotLaw n ε h) (fun y =>
      singleFirst ε h (gainPilot n y)-ε*gainDerivative rawSignScore h) (5*ε^2) := by
  have he := hp.pos
  have hb := biasUnit_pos
  have ha := (gainPilot_abs hp hh).scale (2*capBiasUnit*ε) (by positivity)
  have hc := (gainPilot_bound hp hh).square.scale 2 (by norm_num)
  apply (hc.add ha).relax
    (show 2*(0.85*ε)^2+2*capBiasUnit*ε*(0.85*ε) ≤ 5*ε^2 by
      linarith only [mul_le_mul_of_nonneg_right biasUnit_bounds.2.2.2 (sq_nonneg ε),sq_nonneg ε])
    |>.shrink
  · exact ((singleFirst_meas hh hp.unit).comp (gainPilot_meas n)).sub_const _
  · exact ae_of_all _ fun _ => singleFirst_error hh hp.unit _

end
end V8.RealModel
