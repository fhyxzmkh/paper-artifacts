import V8Math.ScreenA198400Numeric
import V8Math.ScreenA198400Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Design : CheckedDesign 153000 25 125 115 1950000 :=
  screenA198400Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain125Cap115_eq_node i)
    screenA198400CutBounds_nonneg.1 screenA198400CutBounds_nonneg.2.1
    screenA198400CutBounds_nonneg.2.2.1 screenA198400CutBounds_nonneg.2.2.2

theorem screenA198400RiskBound_lt : screenA198400Design.riskBound < (19651:ℝ)/10^6 :=
  screenA198400Design.riskBound_lt_millionths (by decide) (by decide) screenA198400Bound_lt_millionths

theorem screenA198400RiskBound_ceiling : ⌈screenA198400Design.riskBound*10^6⌉ = (19651:ℤ) :=
  screenA198400Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA198400Bound_lt_millionths

end V8.RealModel.ScreenGrid
