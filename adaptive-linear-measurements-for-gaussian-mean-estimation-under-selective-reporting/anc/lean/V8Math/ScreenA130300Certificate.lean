import V8Math.ScreenA130300Numeric
import V8Math.ScreenA130300Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Design : CheckedDesign 98000 23 100 92 1850000 :=
  screenA130300Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA130300CutBounds_nonneg.1 screenA130300CutBounds_nonneg.2.1
    screenA130300CutBounds_nonneg.2.2.1 screenA130300CutBounds_nonneg.2.2.2

theorem screenA130300RiskBound_lt : screenA130300Design.riskBound < (20676:ℝ)/10^6 :=
  screenA130300Design.riskBound_lt_millionths (by decide) (by decide) screenA130300Bound_lt_millionths

theorem screenA130300RiskBound_ceiling : ⌈screenA130300Design.riskBound*10^6⌉ = (20676:ℤ) :=
  screenA130300Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA130300Bound_lt_millionths

end V8.RealModel.ScreenGrid
