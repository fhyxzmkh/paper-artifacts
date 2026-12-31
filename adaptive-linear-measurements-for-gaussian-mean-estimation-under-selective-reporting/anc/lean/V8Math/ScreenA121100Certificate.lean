import V8Math.ScreenA121100Numeric
import V8Math.ScreenA121100Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Design : CheckedDesign 91000 23 100 92 1850000 :=
  screenA121100Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA121100CutBounds_nonneg.1 screenA121100CutBounds_nonneg.2.1
    screenA121100CutBounds_nonneg.2.2.1 screenA121100CutBounds_nonneg.2.2.2

theorem screenA121100RiskBound_lt : screenA121100Design.riskBound < (20864:ℝ)/10^6 :=
  screenA121100Design.riskBound_lt_millionths (by decide) (by decide) screenA121100Bound_lt_millionths

theorem screenA121100RiskBound_ceiling : ⌈screenA121100Design.riskBound*10^6⌉ = (20864:ℤ) :=
  screenA121100Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA121100Bound_lt_millionths

end V8.RealModel.ScreenGrid
