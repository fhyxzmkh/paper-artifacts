import V8Math.ScreenA230300Numeric
import V8Math.ScreenA230300Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Design : CheckedDesign 178000 25 125 115 1950000 :=
  screenA230300Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain125Cap115_eq_node i)
    screenA230300CutBounds_nonneg.1 screenA230300CutBounds_nonneg.2.1
    screenA230300CutBounds_nonneg.2.2.1 screenA230300CutBounds_nonneg.2.2.2

theorem screenA230300RiskBound_lt : screenA230300Design.riskBound < (19314:ℝ)/10^6 :=
  screenA230300Design.riskBound_lt_millionths (by decide) (by decide) screenA230300Bound_lt_millionths

theorem screenA230300RiskBound_ceiling : ⌈screenA230300Design.riskBound*10^6⌉ = (19314:ℤ) :=
  screenA230300Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA230300Bound_lt_millionths

end V8.RealModel.ScreenGrid
