import V8Math.ScreenA185700Numeric
import V8Math.ScreenA185700Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA185700Design : CheckedDesign 142000 24 100 92 1900000 :=
  screenA185700Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA185700CutBounds_nonneg.1 screenA185700CutBounds_nonneg.2.1
    screenA185700CutBounds_nonneg.2.2.1 screenA185700CutBounds_nonneg.2.2.2

theorem screenA185700RiskBound_lt : screenA185700Design.riskBound < (19810:ℝ)/10^6 :=
  screenA185700Design.riskBound_lt_millionths (by decide) (by decide) screenA185700Bound_lt_millionths

theorem screenA185700RiskBound_ceiling : ⌈screenA185700Design.riskBound*10^6⌉ = (19810:ℤ) :=
  screenA185700Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA185700Bound_lt_millionths

end V8.RealModel.ScreenGrid
