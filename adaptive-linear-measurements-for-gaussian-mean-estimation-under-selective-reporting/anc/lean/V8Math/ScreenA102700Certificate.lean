import V8Math.ScreenA102700Numeric
import V8Math.ScreenA102700Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Design : CheckedDesign 76000 23 100 92 1800000 :=
  screenA102700Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA102700CutBounds_nonneg.1 screenA102700CutBounds_nonneg.2.1
    screenA102700CutBounds_nonneg.2.2.1 screenA102700CutBounds_nonneg.2.2.2

theorem screenA102700RiskBound_lt : screenA102700Design.riskBound < (21307:ℝ)/10^6 :=
  screenA102700Design.riskBound_lt_millionths (by decide) (by decide) screenA102700Bound_lt_millionths

theorem screenA102700RiskBound_ceiling : ⌈screenA102700Design.riskBound*10^6⌉ = (21307:ℤ) :=
  screenA102700Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA102700Bound_lt_millionths

end V8.RealModel.ScreenGrid
