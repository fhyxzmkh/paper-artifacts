import V8Math.ScreenA106600Numeric
import V8Math.ScreenA106600Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Design : CheckedDesign 79000 23 100 92 1800000 :=
  screenA106600Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA106600CutBounds_nonneg.1 screenA106600CutBounds_nonneg.2.1
    screenA106600CutBounds_nonneg.2.2.1 screenA106600CutBounds_nonneg.2.2.2

theorem screenA106600RiskBound_lt : screenA106600Design.riskBound < (21204:ℝ)/10^6 :=
  screenA106600Design.riskBound_lt_millionths (by decide) (by decide) screenA106600Bound_lt_millionths

theorem screenA106600RiskBound_ceiling : ⌈screenA106600Design.riskBound*10^6⌉ = (21204:ℤ) :=
  screenA106600Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA106600Bound_lt_millionths

end V8.RealModel.ScreenGrid
