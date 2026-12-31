import V8Math.ScreenA125000Numeric
import V8Math.ScreenA125000Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Design : CheckedDesign 94000 23 100 92 1850000 :=
  screenA125000Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA125000CutBounds_nonneg.1 screenA125000CutBounds_nonneg.2.1
    screenA125000CutBounds_nonneg.2.2.1 screenA125000CutBounds_nonneg.2.2.2

theorem screenA125000RiskBound_lt : screenA125000Design.riskBound < (20781:ℝ)/10^6 :=
  screenA125000Design.riskBound_lt_millionths (by decide) (by decide) screenA125000Bound_lt_millionths

theorem screenA125000RiskBound_ceiling : ⌈screenA125000Design.riskBound*10^6⌉ = (20781:ℤ) :=
  screenA125000Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA125000Bound_lt_millionths

end V8.RealModel.ScreenGrid
