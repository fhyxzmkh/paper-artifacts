import V8Math.CoarseGroup

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def normalizedU (n : ℕ) (ε : ℝ) :=
  1+pilotScale n ε-1/(n:ℝ)-8*ε^2*0.13716510+19*ε^4

variable {n : ℕ} {ε r : ℝ}

theorem normalizedU_eq (hp : PilotBand n ε) :
    capSquare ε*normalizedU n ε = capU (n+48) ε := by
  have h := hp.pos
  have k := hp.npos
  have b := biasUnit_pos
  unfold normalizedU capSquare pilotScale capU capScale
  rw [add_sub_cancel_right]
  unfold capSquare
  field_simp
  ring

theorem PilotBand.one_div_n (hp : PilotBand n ε) : 1/(n:ℝ) ≤ 0.000002 := by
  rw [div_le_iff₀ hp.npos]
  linarith only [hp.nmin]

theorem normalized_coarse (hp : PilotBand n ε) :
    0.97^2+1.01*pilotScale n ε + 8*ε^2*(2*(1.009*4.5)+1)+56*ε^4*4.5^2
      +0.001*ε^4 ≤ normalizedU n ε := by
  unfold normalizedU
  linarith only [hp.one_div_n,hp.scale_bound,pow_le_pow_left₀ hp.pos.le hp.hi 2,
    pow_le_pow_left₀ hp.pos.le hp.hi 4]

def capSlack (n : ℕ) (ε : ℝ) :=
  ε^4*(8*(2*0.91+0.36)+56*0.15^2+0.002)+30*pilotScale n ε*ε^5+116*(8*ε^2)*ε^5

def capSlope (n : ℕ) (ε r : ℝ) :=
  -((1+r)*(1-1/(n:ℝ))) + capBiasUnit*pilotScale n ε
    +8*ε^2*(2*capInfo+14*1.009+3.5)+56*ε^4*3.57

theorem slack_bound (hp : PilotBand n ε) : capSlack n ε < 19*ε^4 := by
  have h₁ := mul_le_mul hp.scale_bound.le hp.hi hp.pos.le (by norm_num)
  have h₂ := pow_le_pow_left₀ hp.pos.le hp.hi 3
  unfold capSlack
  linarith only [mul_le_mul_of_nonneg_right h₁ (pow_nonneg hp.pos.le 4),
    mul_le_mul_of_nonneg_right h₂ (pow_nonneg hp.pos.le 4),pow_pos hp.pos 4]

theorem slope_bound (hp : PilotBand n ε) (hr : 0.97 ≤ r) :
    capSlope n ε r < -1.93 := by
  have h₁ := mul_le_mul (by linarith only [hr] : 1.97 ≤ 1+r)
    (by linarith only [hp.one_div_n] : 0.999998 ≤ 1-1/(n:ℝ)) (by norm_num) (by linarith)
  have h₂ := mul_le_mul biasUnit_upper hp.scale_bound.le hp.scale_pos.le (by norm_num)
  have h₃ := mul_le_mul (pow_le_pow_left₀ hp.pos.le hp.hi 2)
    (show 2*capInfo+14*1.009+3.5 ≤ 2*0.144+14*1.009+3.5 by linarith [capInfo_bounds.2])
    (by linarith [capInfo_bounds.1]) (by norm_num)
  unfold capSlope
  linarith only [h₁,h₂,h₃,pow_le_pow_left₀ hp.pos.le hp.hi 4]

theorem normalized_fine (hp : PilotBand n ε) (hr : 0.97 ≤ r) (hu : r ≤ 1) :
    1+pilotScale n ε-1/(n:ℝ)-8*ε^2*capInfo+capSlack n ε+(1-r)*capSlope n ε r
      ≤ normalizedU n ε := by
  have hs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu)
    (le_trans (slope_bound hp hr).le (by norm_num : (-1.93:ℝ) ≤ 0))
  unfold normalizedU
  linarith only [hs,slack_bound hp,mul_le_mul_of_nonneg_left capInfo_bounds.1.le (sq_nonneg ε)]

end
end V8.RealModel
