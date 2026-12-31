import V8Math.ScreenA165100Numeric
import V8Math.ScreenA165100Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Design : CheckedDesign 126000 24 100 92 1900000 :=
  screenA165100Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA165100CutBounds_nonneg.1 screenA165100CutBounds_nonneg.2.1
    screenA165100CutBounds_nonneg.2.2.1 screenA165100CutBounds_nonneg.2.2.2

theorem screenA165100RiskBound_lt : screenA165100Design.riskBound < (20088:ℝ)/10^6 :=
  screenA165100Design.riskBound_lt_millionths (by decide) (by decide) screenA165100Bound_lt_millionths

theorem screenA165100RiskBound_ceiling : ⌈screenA165100Design.riskBound*10^6⌉ = (20088:ℤ) :=
  screenA165100Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA165100Bound_lt_millionths

end V8.RealModel.ScreenGrid
