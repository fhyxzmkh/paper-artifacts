import V8Math.ScreenA100000Numeric
import V8Math.ScreenA100000Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Design : CheckedDesign 74000 23 100 92 1800000 :=
  screenA100000Block00000_16384.toCheckedDesign rfl rfl rfl rfl balancedTailMicros_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA100000CutBounds_nonneg.1 screenA100000CutBounds_nonneg.2.1
    screenA100000CutBounds_nonneg.2.2.1 screenA100000CutBounds_nonneg.2.2.2

theorem screenA100000RiskBound_lt : screenA100000Design.riskBound < (21378:ℝ)/10^6 :=
  screenA100000Design.riskBound_lt_millionths (by decide) (by decide) screenA100000Bound_lt_millionths

theorem screenA100000RiskBound_ceiling : ⌈screenA100000Design.riskBound*10^6⌉ = (21378:ℤ) :=
  screenA100000Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA100000Bound_lt_millionths

end V8.RealModel.ScreenGrid
