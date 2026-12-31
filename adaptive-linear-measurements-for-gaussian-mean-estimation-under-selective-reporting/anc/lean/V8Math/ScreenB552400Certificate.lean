import V8Math.ScreenB552400Numeric
import V8Math.ScreenB552400Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Design : CheckedDesign 452000 28 200 184 2200000 :=
  screenB552400Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB552400CutBounds_nonneg.1 screenB552400CutBounds_nonneg.2.1
    screenB552400CutBounds_nonneg.2.2.1 screenB552400CutBounds_nonneg.2.2.2

theorem screenB552400RiskBound_lt : screenB552400Design.riskBound < (17523:ℝ)/10^6 :=
  screenB552400Design.riskBound_lt_millionths (by decide) (by decide) screenB552400Bound_lt_millionths

theorem screenB552400RiskBound_ceiling : ⌈screenB552400Design.riskBound*10^6⌉ = (17523:ℤ) :=
  screenB552400Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB552400Bound_lt_millionths

end V8.RealModel.ScreenGrid
