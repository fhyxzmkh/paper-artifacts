import V8Math.ScreenA111900Numeric
import V8Math.ScreenA111900Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Design : CheckedDesign 83000 23 100 92 1800000 :=
  screenA111900Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA111900CutBounds_nonneg.1 screenA111900CutBounds_nonneg.2.1
    screenA111900CutBounds_nonneg.2.2.1 screenA111900CutBounds_nonneg.2.2.2

theorem screenA111900RiskBound_lt : screenA111900Design.riskBound < (21075:ℝ)/10^6 :=
  screenA111900Design.riskBound_lt_millionths (by decide) (by decide) screenA111900Bound_lt_millionths

theorem screenA111900RiskBound_ceiling : ⌈screenA111900Design.riskBound*10^6⌉ = (21075:ℤ) :=
  screenA111900Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA111900Bound_lt_millionths

end V8.RealModel.ScreenGrid
