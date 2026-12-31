import V8Math.ScreenA148300Numeric
import V8Math.ScreenA148300Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Design : CheckedDesign 113000 24 100 92 1900000 :=
  screenA148300Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA148300CutBounds_nonneg.1 screenA148300CutBounds_nonneg.2.1
    screenA148300CutBounds_nonneg.2.2.1 screenA148300CutBounds_nonneg.2.2.2

theorem screenA148300RiskBound_lt : screenA148300Design.riskBound < (20351:ℝ)/10^6 :=
  screenA148300Design.riskBound_lt_millionths (by decide) (by decide) screenA148300Bound_lt_millionths

theorem screenA148300RiskBound_ceiling : ⌈screenA148300Design.riskBound*10^6⌉ = (20351:ℤ) :=
  screenA148300Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA148300Bound_lt_millionths

end V8.RealModel.ScreenGrid
