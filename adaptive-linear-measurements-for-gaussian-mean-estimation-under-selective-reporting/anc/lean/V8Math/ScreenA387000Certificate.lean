import V8Math.ScreenA387000Numeric
import V8Math.ScreenA387000Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Design : CheckedDesign 310000 27 150 138 2100000 :=
  screenA387000Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds balancedGain150_eq_node
    screenA387000CutBounds_nonneg.1 screenA387000CutBounds_nonneg.2.1
    screenA387000CutBounds_nonneg.2.2.1 screenA387000CutBounds_nonneg.2.2.2

theorem screenA387000RiskBound_lt : screenA387000Design.riskBound < (18211:ℝ)/10^6 :=
  screenA387000Design.riskBound_lt_millionths (by decide) (by decide) screenA387000Bound_lt_millionths

theorem screenA387000RiskBound_ceiling : ⌈screenA387000Design.riskBound*10^6⌉ = (18211:ℤ) :=
  screenA387000Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA387000Bound_lt_millionths

end V8.RealModel.ScreenGrid
