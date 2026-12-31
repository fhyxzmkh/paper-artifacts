import V8Math.ScreenA142000Numeric
import V8Math.ScreenA142000Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Design : CheckedDesign 107000 23 100 92 1850000 :=
  screenA142000Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA142000CutBounds_nonneg.1 screenA142000CutBounds_nonneg.2.1
    screenA142000CutBounds_nonneg.2.2.1 screenA142000CutBounds_nonneg.2.2.2

theorem screenA142000RiskBound_lt : screenA142000Design.riskBound < (20459:ℝ)/10^6 :=
  screenA142000Design.riskBound_lt_millionths (by decide) (by decide) screenA142000Bound_lt_millionths

theorem screenA142000RiskBound_ceiling : ⌈screenA142000Design.riskBound*10^6⌉ = (20459:ℤ) :=
  screenA142000Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA142000Bound_lt_millionths

end V8.RealModel.ScreenGrid
