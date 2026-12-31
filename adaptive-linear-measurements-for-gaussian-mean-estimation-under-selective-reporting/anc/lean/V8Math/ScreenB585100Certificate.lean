import V8Math.ScreenB585100Numeric
import V8Math.ScreenB585100Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Design : CheckedDesign 479000 28 200 184 2200000 :=
  screenB585100Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB585100CutBounds_nonneg.1 screenB585100CutBounds_nonneg.2.1
    screenB585100CutBounds_nonneg.2.2.1 screenB585100CutBounds_nonneg.2.2.2

theorem screenB585100RiskBound_lt : screenB585100Design.riskBound < (17418:ℝ)/10^6 :=
  screenB585100Design.riskBound_lt_millionths (by decide) (by decide) screenB585100Bound_lt_millionths

theorem screenB585100RiskBound_ceiling : ⌈screenB585100Design.riskBound*10^6⌉ = (17418:ℤ) :=
  screenB585100Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB585100Bound_lt_millionths

end V8.RealModel.ScreenGrid
