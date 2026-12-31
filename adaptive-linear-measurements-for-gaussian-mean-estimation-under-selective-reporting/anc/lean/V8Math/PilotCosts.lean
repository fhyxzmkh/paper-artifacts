import V8Math.SignCosts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

def signOffsetA (n : ℕ) (ε : ℝ) (y : Fin n → ℝ) := signA (pilotA n ε y) ε + capInfo
def signOffsetB (n : ℕ) (ε : ℝ) (y : Fin n → ℝ) := signB (pilotA n ε y) ε - capInfo

theorem pilotA_offset (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (signOffsetA n ε) (ε^2*0.38*2.35) := by
  have hi := (pilotRest_norm hp hh hr).scale (ε^2*0.38) (by positivity)
  have hm : Measurable (signOffsetA n ε) :=
    ((signA_meas ε).comp (pilotA_meas n ε)).add_const _
  apply hi.shrink hm
  exact (goodLaw_near n ε hh hr).mono fun _ hz => signA_error (pairC_near hz) hp.small hp.pos

theorem pilotB_offset (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (signOffsetB n ε) (0.36*ε^2) := by
  have hi := (pilotQuad_norm hp hh hr).add ((pilotRest_norm hp hh hr).scale ε hp.pos.le)
  have hu := hi.scale (ε^2*0.355) (by positivity)
  have h1 : √(0.936:ℝ) ≤ 0.968 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h2 : ε^2*0.355*(√0.936+ε*2.35) ≤ 0.36*ε^2 := by
    rw [mul_assoc,mul_comm (0.36:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h1,hp.hi]) (sq_nonneg _)
  have hm : Measurable (signOffsetB n ε) :=
    ((signB_meas ε).comp (pilotA_meas n ε)).sub_const _
  apply (hu.relax h2).shrink hm
  exact (goodLaw_near n ε hh hr).mono fun _ hz => signB_error (pairC_near hz) hp.small

theorem pilotZ_good (hp : PilotBand n ε) (hh : BandShape h) :
    RmsBound (goodLaw n ε h) (pilotZ n ε) 1.009 :=
  ⟨(pilotZ_lp hp hh).restrict _,(pilot_restricted_norm hp hh _).le⟩

theorem pilotA_cost (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, pilotZ n ε y*(signA (pilotA n ε y) ε+capInfo) ∂goodLaw n ε h) ≤ 0.91*ε^2 := by
  have h1 := pilotZ_good hp hh
  have h2 := pilotA_offset hp hh hr
  refine ((le_abs_self _).trans (integral_cauchy h1.lp h2.lp)).trans ?_
  refine (mul_le_mul h1.bound h2.bound (rms_nonneg _ _) (by norm_num)).trans ?_
  linarith only [sq_nonneg ε]

theorem pilotB_cost (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, signB (pilotA n ε y) ε-capInfo ∂goodLaw n ε h) ≤ 0.36*ε^2 := by
  let _ := hh.prob hp.unit
  have h1 := pilotB_offset hp hh hr
  have h2 : RmsBound (goodLaw n ε h) (fun _ => 1) 1 :=
    RmsBound.of_uniform (goodLaw_le hp hh) measurable_const zero_le_one
      (ae_of_all _ fun _ => abs_one.le)
  have hx := integral_cauchy h1.lp h2.lp
  simp only [mul_one] at hx
  have hm := mul_le_mul h1.bound h2.bound (rms_nonneg _ _) (by positivity)
  rw [mul_one] at hm
  exact (le_abs_self _).trans (hx.trans hm)

end
end V8.RealModel
