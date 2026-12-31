import V8Math.ScreenA537900Numeric
import V8Math.ScreenA537900Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Design : CheckedDesign 440000 28 200 184 2200000 :=
  screenA537900Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenA537900CutBounds_nonneg.1 screenA537900CutBounds_nonneg.2.1
    screenA537900CutBounds_nonneg.2.2.1 screenA537900CutBounds_nonneg.2.2.2

theorem screenA537900RiskBound_lt : screenA537900Design.riskBound < (17572:ℝ)/10^6 :=
  screenA537900Design.riskBound_lt_millionths (by decide) (by decide) screenA537900Bound_lt_millionths

theorem screenA537900RiskBound_ceiling : ⌈screenA537900Design.riskBound*10^6⌉ = (17572:ℤ) :=
  screenA537900Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA537900Bound_lt_millionths

end V8.RealModel.ScreenGrid
