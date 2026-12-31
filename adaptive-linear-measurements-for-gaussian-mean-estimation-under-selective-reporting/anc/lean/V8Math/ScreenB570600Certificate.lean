import V8Math.ScreenB570600Numeric
import V8Math.ScreenB570600Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Design : CheckedDesign 467000 28 200 184 2200000 :=
  screenB570600Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB570600CutBounds_nonneg.1 screenB570600CutBounds_nonneg.2.1
    screenB570600CutBounds_nonneg.2.2.1 screenB570600CutBounds_nonneg.2.2.2

theorem screenB570600RiskBound_lt : screenB570600Design.riskBound < (17463:ℝ)/10^6 :=
  screenB570600Design.riskBound_lt_millionths (by decide) (by decide) screenB570600Bound_lt_millionths

theorem screenB570600RiskBound_ceiling : ⌈screenB570600Design.riskBound*10^6⌉ = (17463:ℤ) :=
  screenB570600Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB570600Bound_lt_millionths

end V8.RealModel.ScreenGrid
