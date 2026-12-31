import V8Math.ScreenA135500Numeric
import V8Math.ScreenA135500Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Design : CheckedDesign 102000 23 100 92 1850000 :=
  screenA135500Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA135500CutBounds_nonneg.1 screenA135500CutBounds_nonneg.2.1
    screenA135500CutBounds_nonneg.2.2.1 screenA135500CutBounds_nonneg.2.2.2

theorem screenA135500RiskBound_lt : screenA135500Design.riskBound < (20577:ℝ)/10^6 :=
  screenA135500Design.riskBound_lt_millionths (by decide) (by decide) screenA135500Bound_lt_millionths

theorem screenA135500RiskBound_ceiling : ⌈screenA135500Design.riskBound*10^6⌉ = (20577:ℤ) :=
  screenA135500Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA135500Bound_lt_millionths

end V8.RealModel.ScreenGrid
