import V8Math.ScreenA104000Numeric
import V8Math.ScreenA104000Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Design : CheckedDesign 77000 23 100 92 1800000 :=
  screenA104000Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA104000CutBounds_nonneg.1 screenA104000CutBounds_nonneg.2.1
    screenA104000CutBounds_nonneg.2.2.1 screenA104000CutBounds_nonneg.2.2.2

theorem screenA104000RiskBound_lt : screenA104000Design.riskBound < (21272:ℝ)/10^6 :=
  screenA104000Design.riskBound_lt_millionths (by decide) (by decide) screenA104000Bound_lt_millionths

theorem screenA104000RiskBound_ceiling : ⌈screenA104000Design.riskBound*10^6⌉ = (21272:ℤ) :=
  screenA104000Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA104000Bound_lt_millionths

end V8.RealModel.ScreenGrid
