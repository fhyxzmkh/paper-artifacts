import V8Math.ScreenA322300Numeric
import V8Math.ScreenA322300Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Design : CheckedDesign 255000 26 150 138 2050000 :=
  screenA322300Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds balancedGain150_eq_node
    screenA322300CutBounds_nonneg.1 screenA322300CutBounds_nonneg.2.1
    screenA322300CutBounds_nonneg.2.2.1 screenA322300CutBounds_nonneg.2.2.2

theorem screenA322300RiskBound_lt : screenA322300Design.riskBound < (18584:ℝ)/10^6 :=
  screenA322300Design.riskBound_lt_millionths (by decide) (by decide) screenA322300Bound_lt_millionths

theorem screenA322300RiskBound_ceiling : ⌈screenA322300Design.riskBound*10^6⌉ = (18584:ℤ) :=
  screenA322300Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA322300Bound_lt_millionths

end V8.RealModel.ScreenGrid
