import V8Math.ScreenB564600Numeric
import V8Math.ScreenB564600Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Design : CheckedDesign 462000 28 200 184 2200000 :=
  screenB564600Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB564600CutBounds_nonneg.1 screenB564600CutBounds_nonneg.2.1
    screenB564600CutBounds_nonneg.2.2.1 screenB564600CutBounds_nonneg.2.2.2

theorem screenB564600RiskBound_lt : screenB564600Design.riskBound < (17483:ℝ)/10^6 :=
  screenB564600Design.riskBound_lt_millionths (by decide) (by decide) screenB564600Bound_lt_millionths

theorem screenB564600RiskBound_ceiling : ⌈screenB564600Design.riskBound*10^6⌉ = (17483:ℤ) :=
  screenB564600Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB564600Bound_lt_millionths

end V8.RealModel.ScreenGrid
