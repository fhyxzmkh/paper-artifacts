import V8Math.RiskScale

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def highZ (n : ℕ) (ε r : ℝ) :=
  r^2*(1-1/(n:ℝ))+pilotScale n ε*(1+capBiasUnit*(1-r)+30*ε^5)
def highZA (ε r : ℝ) := 0.91*ε^2-capInfo*r+capInfo*(1/10^17)+1.009*(7*(1-r))
def highB (ε r : ℝ) := 0.36*ε^2+capInfo+(3.5*(1-r)+116*ε^5)
def highAA (r : ℝ) := 0.15^2+3.57*(1-r)

theorem highAA_bound {r : ℝ} (hr : 0.97 ≤ r) (hu : r ≤ 1) :
    (0.15+7*(1-r))^2 ≤ highAA r := by
  unfold highAA
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu)]

theorem pilot_mean_slack {n : ℕ} {ε : ℝ} (hp : PilotBand n ε) :
    8*ε^2*2*(capInfo*(1/10^17)) ≤ 0.001*ε^4 := by
  have hv : 16*(capInfo*(1/10^17)) ≤ 0.001*ε^2 := by
    linarith only [capInfo_bounds.2,pow_le_pow_left₀ (by norm_num) hp.lo 2]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg ε)]

theorem highRisk_budget {n : ℕ} {ε : ℝ} (hp : PilotBand n ε) (r : ℝ) :
    highZ n ε r+8*ε^2*(2*highZA ε r+highB ε r)+56*ε^4*highAA r+0.001*ε^4 ≤
      1+pilotScale n ε-1/(n:ℝ)-8*ε^2*capInfo+capSlack n ε+(1-r)*capSlope n ε r := by
  unfold highZ highZA highB highAA capSlack capSlope
  linarith only [pilot_mean_slack hp]

end
end V8.RealModel
