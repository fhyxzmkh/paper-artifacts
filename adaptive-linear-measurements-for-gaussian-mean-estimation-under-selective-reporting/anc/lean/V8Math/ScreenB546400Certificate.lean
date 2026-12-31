import V8Math.ScreenB546400Numeric
import V8Math.ScreenB546400Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Design : CheckedDesign 447000 28 200 184 2200000 :=
  screenB546400Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB546400CutBounds_nonneg.1 screenB546400CutBounds_nonneg.2.1
    screenB546400CutBounds_nonneg.2.2.1 screenB546400CutBounds_nonneg.2.2.2

theorem screenB546400RiskBound_lt : screenB546400Design.riskBound < (17543:ℝ)/10^6 :=
  screenB546400Design.riskBound_lt_millionths (by decide) (by decide) screenB546400Bound_lt_millionths

theorem screenB546400RiskBound_ceiling : ⌈screenB546400Design.riskBound*10^6⌉ = (17543:ℤ) :=
  screenB546400Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB546400Bound_lt_millionths

end V8.RealModel.ScreenGrid
