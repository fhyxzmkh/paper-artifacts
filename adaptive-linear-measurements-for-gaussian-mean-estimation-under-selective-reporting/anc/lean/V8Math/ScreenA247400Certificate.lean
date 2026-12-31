import V8Math.ScreenA247400Numeric
import V8Math.ScreenA247400Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Design : CheckedDesign 193000 26 150 138 2000000 :=
  screenA247400Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds balancedGain150_eq_node
    screenA247400CutBounds_nonneg.1 screenA247400CutBounds_nonneg.2.1
    screenA247400CutBounds_nonneg.2.2.1 screenA247400CutBounds_nonneg.2.2.2

theorem screenA247400RiskBound_lt : screenA247400Design.riskBound < (19151:ℝ)/10^6 :=
  screenA247400Design.riskBound_lt_millionths (by decide) (by decide) screenA247400Bound_lt_millionths

theorem screenA247400RiskBound_ceiling : ⌈screenA247400Design.riskBound*10^6⌉ = (19151:ℤ) :=
  screenA247400Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA247400Bound_lt_millionths

end V8.RealModel.ScreenGrid
