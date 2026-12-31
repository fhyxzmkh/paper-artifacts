import V8Math.ScreenA353500Numeric
import V8Math.ScreenA353500Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Design : CheckedDesign 280000 26 150 138 2050000 :=
  screenA353500Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds balancedGain150_eq_node
    screenA353500CutBounds_nonneg.1 screenA353500CutBounds_nonneg.2.1
    screenA353500CutBounds_nonneg.2.2.1 screenA353500CutBounds_nonneg.2.2.2

theorem screenA353500RiskBound_lt : screenA353500Design.riskBound < (18397:ℝ)/10^6 :=
  screenA353500Design.riskBound_lt_millionths (by decide) (by decide) screenA353500Bound_lt_millionths

theorem screenA353500RiskBound_ceiling : ⌈screenA353500Design.riskBound*10^6⌉ = (18397:ℤ) :=
  screenA353500Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA353500Bound_lt_millionths

end V8.RealModel.ScreenGrid
