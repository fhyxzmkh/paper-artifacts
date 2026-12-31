import V8Math.ScreenA606900Numeric
import V8Math.ScreenA606900Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Design : CheckedDesign 497000 28 200 184 2200000 :=
  screenA606900Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenA606900CutBounds_nonneg.1 screenA606900CutBounds_nonneg.2.1
    screenA606900CutBounds_nonneg.2.2.1 screenA606900CutBounds_nonneg.2.2.2

theorem screenA606900RiskBound_lt : screenA606900Design.riskBound < (17352:ℝ)/10^6 :=
  screenA606900Design.riskBound_lt_millionths (by decide) (by decide) screenA606900Bound_lt_millionths

theorem screenA606900RiskBound_ceiling : ⌈screenA606900Design.riskBound*10^6⌉ = (17352:ℤ) :=
  screenA606900Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA606900Bound_lt_millionths

end V8.RealModel.ScreenGrid
