import V8Math.ScreenA114500Numeric
import V8Math.ScreenA114500Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Design : CheckedDesign 85000 23 100 92 1800000 :=
  screenA114500Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA114500CutBounds_nonneg.1 screenA114500CutBounds_nonneg.2.1
    screenA114500CutBounds_nonneg.2.2.1 screenA114500CutBounds_nonneg.2.2.2

theorem screenA114500RiskBound_lt : screenA114500Design.riskBound < (21013:ℝ)/10^6 :=
  screenA114500Design.riskBound_lt_millionths (by decide) (by decide) screenA114500Bound_lt_millionths

theorem screenA114500RiskBound_ceiling : ⌈screenA114500Design.riskBound*10^6⌉ = (21013:ℤ) :=
  screenA114500Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA114500Bound_lt_millionths

end V8.RealModel.ScreenGrid
