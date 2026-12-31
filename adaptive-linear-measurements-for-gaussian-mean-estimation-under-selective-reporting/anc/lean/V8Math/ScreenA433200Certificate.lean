import V8Math.ScreenA433200Numeric
import V8Math.ScreenA433200Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Design : CheckedDesign 350000 28 200 184 2150000 :=
  screenA433200Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenA433200CutBounds_nonneg.1 screenA433200CutBounds_nonneg.2.1
    screenA433200CutBounds_nonneg.2.2.1 screenA433200CutBounds_nonneg.2.2.2

theorem screenA433200RiskBound_lt : screenA433200Design.riskBound < (17987:ℝ)/10^6 :=
  screenA433200Design.riskBound_lt_millionths (by decide) (by decide) screenA433200Bound_lt_millionths

theorem screenA433200RiskBound_ceiling : ⌈screenA433200Design.riskBound*10^6⌉ = (17987:ℤ) :=
  screenA433200Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA433200Bound_lt_millionths

end V8.RealModel.ScreenGrid
