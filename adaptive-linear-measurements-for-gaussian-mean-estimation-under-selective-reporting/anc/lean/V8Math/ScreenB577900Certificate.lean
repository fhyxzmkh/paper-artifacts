import V8Math.ScreenB577900Numeric
import V8Math.ScreenB577900Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Design : CheckedDesign 473000 28 200 184 2200000 :=
  screenB577900Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB577900CutBounds_nonneg.1 screenB577900CutBounds_nonneg.2.1
    screenB577900CutBounds_nonneg.2.2.1 screenB577900CutBounds_nonneg.2.2.2

theorem screenB577900RiskBound_lt : screenB577900Design.riskBound < (17440:ℝ)/10^6 :=
  screenB577900Design.riskBound_lt_millionths (by decide) (by decide) screenB577900Bound_lt_millionths

theorem screenB577900RiskBound_ceiling : ⌈screenB577900Design.riskBound*10^6⌉ = (17440:ℤ) :=
  screenB577900Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB577900Bound_lt_millionths

end V8.RealModel.ScreenGrid
