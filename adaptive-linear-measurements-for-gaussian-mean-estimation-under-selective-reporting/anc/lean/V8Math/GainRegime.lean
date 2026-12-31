import V8Math.GainPilot

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure GainRegime (n : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  upper : ε ≤ 0.0001
  size : 1000 ≤ (n:ℝ)*ε^2

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem GainRegime.unit (hp : GainRegime n ε) : ε ∈ Icc (0:ℝ) 1 :=
  ⟨hp.pos.le,hp.upper.trans (by norm_num)⟩

theorem GainRegime.npos (hp : GainRegime n ε) : 0 < (n:ℝ) := by
  by_contra! h
  linarith only [hp.size,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ε)]

theorem gainNoise_bound (hp : GainRegime n ε) (hh : BandShape h) :
    FourthBound (pilotLaw n ε h) (gainNoise n ε h) (0.05*ε) := by
  let _ := hh.prob hp.unit
  have hn := hp.npos
  have he := hp.pos
  refine FourthBound.of_four (gainNoise_lp hh hp.unit hn) (by positivity)
    ((gainNoise_fourth hh ⟨he.le,hp.upper.trans (by norm_num)⟩ hn).trans ?_)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  linarith only [pow_le_pow_left₀ (by norm_num) hp.size 2]

theorem gainPilot_bound (hp : GainRegime n ε) (hh : BandShape h) :
    FourthBound (pilotLaw n ε h) (gainPilot n) (0.85*ε) := by
  let _ := hh.prob hp.unit
  have h' := ((gainNoise_bound hp hh).add_const (gainOffset ε h)).relax
    (show 0.05*ε+|gainOffset ε h| ≤ 0.85*ε by linarith only [gainOffset_le hh hp.pos.le])
  simpa only [gainNoise,sub_add_cancel] using h'

theorem gainPilot_second (hp : GainRegime n ε) (hh : BandShape h) :
    (∫ y, gainPilot n y^2 ∂pilotLaw n ε h) ≤ ε^2 := by
  have h1 := (gainPilot_bound hp hh).second.relax (show 0.85*ε ≤ ε by linarith [hp.pos])
  rw [← rms_sq]
  exact pow_le_pow_left₀ (rms_nonneg _ _) h1.bound 2

theorem gainPilot_abs (hp : GainRegime n ε) (hh : BandShape h) :
    RmsBound (pilotLaw n ε h) (fun y => |gainPilot n y|) (0.85*ε) := by
  have hb := (gainPilot_bound hp hh).second
  refine ⟨hb.lp.abs,?_⟩
  simpa only [rms,sq_abs] using hb.bound

end
end V8.RealModel
