import V8Math.ScreenB536700Numeric
import V8Math.ScreenB536700Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Design : CheckedDesign 439000 28 200 184 2200000 :=
  screenB536700Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB536700CutBounds_nonneg.1 screenB536700CutBounds_nonneg.2.1
    screenB536700CutBounds_nonneg.2.2.1 screenB536700CutBounds_nonneg.2.2.2

theorem screenB536700RiskBound_lt : screenB536700Design.riskBound < (17577:ℝ)/10^6 :=
  screenB536700Design.riskBound_lt_millionths (by decide) (by decide) screenB536700Bound_lt_millionths

theorem screenB536700RiskBound_ceiling : ⌈screenB536700Design.riskBound*10^6⌉ = (17577:ℤ) :=
  screenB536700Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB536700Bound_lt_millionths

end V8.RealModel.ScreenGrid
