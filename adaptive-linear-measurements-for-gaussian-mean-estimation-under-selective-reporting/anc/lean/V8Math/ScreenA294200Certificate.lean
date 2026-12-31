import V8Math.ScreenA294200Numeric
import V8Math.ScreenA294200Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Design : CheckedDesign 230000 26 150 138 2000000 :=
  screenA294200Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds balancedGain150_eq_node
    screenA294200CutBounds_nonneg.1 screenA294200CutBounds_nonneg.2.1
    screenA294200CutBounds_nonneg.2.2.1 screenA294200CutBounds_nonneg.2.2.2

theorem screenA294200RiskBound_lt : screenA294200Design.riskBound < (18781:ℝ)/10^6 :=
  screenA294200Design.riskBound_lt_millionths (by decide) (by decide) screenA294200Bound_lt_millionths

theorem screenA294200RiskBound_ceiling : ⌈screenA294200Design.riskBound*10^6⌉ = (18781:ℤ) :=
  screenA294200Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA294200Bound_lt_millionths

end V8.RealModel.ScreenGrid
