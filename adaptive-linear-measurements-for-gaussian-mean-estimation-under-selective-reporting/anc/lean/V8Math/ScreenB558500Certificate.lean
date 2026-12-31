import V8Math.ScreenB558500Numeric
import V8Math.ScreenB558500Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Design : CheckedDesign 457000 28 200 184 2200000 :=
  screenB558500Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB558500CutBounds_nonneg.1 screenB558500CutBounds_nonneg.2.1
    screenB558500CutBounds_nonneg.2.2.1 screenB558500CutBounds_nonneg.2.2.2

theorem screenB558500RiskBound_lt : screenB558500Design.riskBound < (17503:ℝ)/10^6 :=
  screenB558500Design.riskBound_lt_millionths (by decide) (by decide) screenB558500Bound_lt_millionths

theorem screenB558500RiskBound_ceiling : ⌈screenB558500Design.riskBound*10^6⌉ = (17503:ℤ) :=
  screenB558500Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB558500Bound_lt_millionths

end V8.RealModel.ScreenGrid
