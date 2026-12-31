import V8Math.ScreenB592400Numeric
import V8Math.ScreenB592400Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Design : CheckedDesign 485000 28 200 184 2200000 :=
  screenB592400Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB592400CutBounds_nonneg.1 screenB592400CutBounds_nonneg.2.1
    screenB592400CutBounds_nonneg.2.2.1 screenB592400CutBounds_nonneg.2.2.2

theorem screenB592400RiskBound_lt : screenB592400Design.riskBound < (17395:ℝ)/10^6 :=
  screenB592400Design.riskBound_lt_millionths (by decide) (by decide) screenB592400Bound_lt_millionths

theorem screenB592400RiskBound_ceiling : ⌈screenB592400Design.riskBound*10^6⌉ = (17395:ℤ) :=
  screenB592400Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB592400Bound_lt_millionths

end V8.RealModel.ScreenGrid
