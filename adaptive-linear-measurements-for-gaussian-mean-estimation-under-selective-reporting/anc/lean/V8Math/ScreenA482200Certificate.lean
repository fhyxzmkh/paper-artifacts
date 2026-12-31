import V8Math.ScreenA482200Numeric
import V8Math.ScreenA482200Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Design : CheckedDesign 390000 28 200 184 2150000 :=
  screenA482200Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenA482200CutBounds_nonneg.1 screenA482200CutBounds_nonneg.2.1
    screenA482200CutBounds_nonneg.2.2.1 screenA482200CutBounds_nonneg.2.2.2

theorem screenA482200RiskBound_lt : screenA482200Design.riskBound < (17781:ℝ)/10^6 :=
  screenA482200Design.riskBound_lt_millionths (by decide) (by decide) screenA482200Bound_lt_millionths

theorem screenA482200RiskBound_ceiling : ⌈screenA482200Design.riskBound*10^6⌉ = (17781:ℤ) :=
  screenA482200Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA482200Bound_lt_millionths

end V8.RealModel.ScreenGrid
