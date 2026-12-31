import V8Math.ScreenB599700Numeric
import V8Math.ScreenB599700Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Design : CheckedDesign 491000 28 200 184 2200000 :=
  screenB599700Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB599700CutBounds_nonneg.1 screenB599700CutBounds_nonneg.2.1
    screenB599700CutBounds_nonneg.2.2.1 screenB599700CutBounds_nonneg.2.2.2

theorem screenB599700RiskBound_lt : screenB599700Design.riskBound < (17373:ℝ)/10^6 :=
  screenB599700Design.riskBound_lt_millionths (by decide) (by decide) screenB599700Bound_lt_millionths

theorem screenB599700RiskBound_ceiling : ⌈screenB599700Design.riskBound*10^6⌉ = (17373:ℤ) :=
  screenB599700Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB599700Bound_lt_millionths

end V8.RealModel.ScreenGrid
