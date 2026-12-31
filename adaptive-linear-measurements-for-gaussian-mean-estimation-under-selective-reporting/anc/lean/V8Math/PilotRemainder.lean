import V8Math.PilotLead

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem pilotTriple_norm (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms standardG (pairF (pilotA n ε y) ε)^3) 0.127 := by
  have h1 := pilotA3_norm hp hh hr
  have h2 := (pilotD_norm hp hh hr).scale (3*0.01*(1.88+0.02914)^2) (by norm_num)
  have h3 : √(0.0041:ℝ) ≤ 0.065 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb := (h1.add h2).relax (show √(0.0041:ℝ)+(3*0.01*(1.88+0.02914)^2)*0.5618 ≤ 0.127
    by linarith only [h3])
  have hm := measurable_rms (P := standardG) (f := fun y => pairF (pilotA n ε y) ε)
    (meas_pairF ε ((pilotA_meas _ _).comp measurable_fst) measurable_snd)
  apply hb.shrink (hm.pow_const (3:ℕ))
  filter_upwards [goodLaw_near n ε hh hr] with y hy
  rw [abs_of_nonneg (pow_nonneg (rms_nonneg _ _) _)]
  exact groupTriple_split hy hp.small

theorem groupRest_numeric :
    √(3*1.38+6*0.032 : ℝ)+√3*0.0608+0.127 < 2.35 := by
  have h1 : √(3*1.38+6*0.032 : ℝ) ≤ 2.082 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h2 : √(3:ℝ) ≤ 1.733 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith only [h1,h2]

theorem pilotRest_exact (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms groupG (groupRest (pilotA n ε y) ε))
      (√(3*1.38+6*0.032)+√3*0.0608+0.127) := by
  have h1 := pilotLead_norm hp hh hr
  have h2 := (pilotLast_norm hp hh hr).scale (√3) (Real.sqrt_nonneg _)
  have h3 := pilotTriple_norm hp hh hr
  have hm := measurable_rms (P := groupG) (f := fun y => groupRest (pilotA n ε y) ε)
    (meas_groupRest ε ((pilotA_meas _ _).comp measurable_fst) measurable_snd)
  apply ((h1.add h2).add h3).shrink hm
  filter_upwards [goodLaw_near n ε hh hr] with y hy
  rw [abs_of_nonneg (rms_nonneg _ _)]
  exact groupRest_rms (pairC_near hy) hp.small

theorem pilotRest_norm (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms groupG (groupRest (pilotA n ε y) ε)) 2.35 :=
  (pilotRest_exact hp hh hr).relax groupRest_numeric.le

theorem groupRest_averaged (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    √(∫ y, ∫ p, groupRest (pairC*pilotZ n ε y) ε p^2 ∂groupG ∂goodLaw n ε h) < 2.35 := by
  have hb := (pilotRest_exact hp hh hr).bound.trans_lt groupRest_numeric
  rw [rms] at hb
  simp_rw [rms_sq,pilotA] at hb
  exact hb

end
end V8.RealModel
