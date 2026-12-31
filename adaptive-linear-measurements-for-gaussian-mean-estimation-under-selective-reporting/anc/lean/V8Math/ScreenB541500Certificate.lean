import V8Math.ScreenB541500Numeric
import V8Math.ScreenB541500Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Design : CheckedDesign 443000 28 200 184 2200000 :=
  screenB541500Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB541500CutBounds_nonneg.1 screenB541500CutBounds_nonneg.2.1
    screenB541500CutBounds_nonneg.2.2.1 screenB541500CutBounds_nonneg.2.2.2

theorem screenB541500RiskBound_lt : screenB541500Design.riskBound < (17560:ℝ)/10^6 :=
  screenB541500Design.riskBound_lt_millionths (by decide) (by decide) screenB541500Bound_lt_millionths

theorem screenB541500RiskBound_ceiling : ⌈screenB541500Design.riskBound*10^6⌉ = (17560:ℤ) :=
  screenB541500Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB541500Bound_lt_millionths

end V8.RealModel.ScreenGrid
