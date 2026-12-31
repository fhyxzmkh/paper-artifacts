import V8Math.ScreenA118500Numeric
import V8Math.ScreenA118500Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Design : CheckedDesign 88000 23 100 92 1800000 :=
  screenA118500Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA118500CutBounds_nonneg.1 screenA118500CutBounds_nonneg.2.1
    screenA118500CutBounds_nonneg.2.2.1 screenA118500CutBounds_nonneg.2.2.2

theorem screenA118500RiskBound_lt : screenA118500Design.riskBound < (20924:ℝ)/10^6 :=
  screenA118500Design.riskBound_lt_millionths (by decide) (by decide) screenA118500Bound_lt_millionths

theorem screenA118500RiskBound_ceiling : ⌈screenA118500Design.riskBound*10^6⌉ = (20924:ℤ) :=
  screenA118500Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA118500Bound_lt_millionths

end V8.RealModel.ScreenGrid
