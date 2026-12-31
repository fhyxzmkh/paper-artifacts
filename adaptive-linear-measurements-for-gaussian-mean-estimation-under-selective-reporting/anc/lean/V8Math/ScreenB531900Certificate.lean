import V8Math.ScreenB531900Numeric
import V8Math.ScreenB531900Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Design : CheckedDesign 435000 28 200 184 2200000 :=
  screenB531900Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain200Cap184_eq_node i)
    screenB531900CutBounds_nonneg.1 screenB531900CutBounds_nonneg.2.1
    screenB531900CutBounds_nonneg.2.2.1 screenB531900CutBounds_nonneg.2.2.2

theorem screenB531900RiskBound_lt : screenB531900Design.riskBound < (17594:ℝ)/10^6 :=
  screenB531900Design.riskBound_lt_millionths (by decide) (by decide) screenB531900Bound_lt_millionths

theorem screenB531900RiskBound_ceiling : ⌈screenB531900Design.riskBound*10^6⌉ = (17594:ℤ) :=
  screenB531900Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenB531900Bound_lt_millionths

end V8.RealModel.ScreenGrid
