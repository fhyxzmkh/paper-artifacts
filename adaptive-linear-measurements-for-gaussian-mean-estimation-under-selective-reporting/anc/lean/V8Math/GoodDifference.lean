import V8Math.RiskCoarse

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

def diffA (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) (y : Fin n → ℝ) :=
  goodA n ε h y-signA (pilotA n ε y) ε
def diffB (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) (y : Fin n → ℝ) :=
  goodB n ε h y-signB (pilotA n ε y) ε

theorem diff_bounds (hp : PilotBand n ε) (hh : BandShape h)
    {y : Fin n → ℝ} (hy : y ∈ pilotGood n ε h) :
    |diffA n ε h y| ≤ 7*(1-shapeBias h) ∧
    |diffB n ε h y| ≤ 3.5*(1-shapeBias h)+116*ε^5 := by
  have hv := cap_replace (z := pilotZ n ε y) hh hp.pos hp.hi hy
  rw [actualA_sign hp.unit,actualB_sign hp.unit] at hv
  exact hv

theorem diff_rms (hp : PilotBand n ε) (hh : BandShape h) :
    RmsBound (goodLaw n ε h) (diffA n ε h) (7*(1-shapeBias h)) ∧
    RmsBound (goodLaw n ε h) (diffB n ε h) (3.5*(1-shapeBias h)+116*ε^5) := by
  let _ := hh.prob hp.unit
  have hv := (ae_restrict_mem (μ := pilotLaw n ε h) (pilotGood_meas n ε h)).mono
    fun _ hy => diff_bounds hp hh hy
  have h₀ := sub_nonneg.mpr (abs_le.mp hh.bias_bound).2
  have h₁ := hp.pos
  have ma : Measurable (diffA n ε h) :=
    (actualA_meas.comp (pilotZ_meas _ _)).sub ((signA_meas ε).comp (pilotA_meas _ _))
  have mb : Measurable (diffB n ε h) :=
    (actualB_meas.comp (pilotZ_meas _ _)).sub ((signB_meas ε).comp (pilotA_meas _ _))
  exact ⟨RmsBound.of_uniform (goodLaw_le hp hh) ma (by positivity) (hv.mono fun _ u => u.1),
    RmsBound.of_uniform (goodLaw_le hp hh) mb (by positivity) (hv.mono fun _ u => u.2)⟩

theorem goodAA_upper (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, goodA n ε h y^2 ∂goodLaw n ε h) ≤ highAA (shapeBias h) := by
  let _ := hh.prob hp.unit
  have hu := (abs_le.mp hh.bias_bound).2
  have ma : Measurable (goodA n ε h) := actualA_meas.comp (pilotZ_meas _ _)
  have hm : RmsBound (goodLaw n ε h) (goodA n ε h) (0.15+7*(1-shapeBias h)) := by
    refine RmsBound.of_uniform (goodLaw_le hp hh) ma (by linarith only [hu]) ?_
    filter_upwards [ae_restrict_mem (pilotGood_meas n ε h),goodLaw_near n ε hh hr] with y hy hy'
    have ha : |signA (pilotA n ε y) ε| < 0.15 := signA_bound hy' hp.small hp.pos
    have hd := (diff_bounds hp hh hy).1
    unfold diffA at hd
    have ht := abs_sub_le (goodA n ε h y) (signA (pilotA n ε y) ε) 0
    simp only [sub_zero] at ht
    linarith only [ht,hd,ha]
  rw [← rms_sq]
  exact (pow_le_pow_left₀ (rms_nonneg _ _) hm.bound _).trans (highAA_bound hr hu)

end
end V8.RealModel
