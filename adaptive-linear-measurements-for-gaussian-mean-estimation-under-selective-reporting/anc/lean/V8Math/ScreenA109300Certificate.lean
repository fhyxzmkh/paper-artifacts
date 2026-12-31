import V8Math.ScreenA109300Numeric
import V8Math.ScreenA109300Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Design : CheckedDesign 81000 23 100 92 1800000 :=
  screenA109300Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA109300CutBounds_nonneg.1 screenA109300CutBounds_nonneg.2.1
    screenA109300CutBounds_nonneg.2.2.1 screenA109300CutBounds_nonneg.2.2.2

theorem screenA109300RiskBound_lt : screenA109300Design.riskBound < (21138:ℝ)/10^6 :=
  screenA109300Design.riskBound_lt_millionths (by decide) (by decide) screenA109300Bound_lt_millionths

theorem screenA109300RiskBound_ceiling : ⌈screenA109300Design.riskBound*10^6⌉ = (21138:ℤ) :=
  screenA109300Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA109300Bound_lt_millionths

end V8.RealModel.ScreenGrid
