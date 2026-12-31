import V8Math.ScreenA213700Numeric
import V8Math.ScreenA213700Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Design : CheckedDesign 165000 25 125 115 1950000 :=
  screenA213700Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain125Cap115_eq_node i)
    screenA213700CutBounds_nonneg.1 screenA213700CutBounds_nonneg.2.1
    screenA213700CutBounds_nonneg.2.2.1 screenA213700CutBounds_nonneg.2.2.2

theorem screenA213700RiskBound_lt : screenA213700Design.riskBound < (19480:ℝ)/10^6 :=
  screenA213700Design.riskBound_lt_millionths (by decide) (by decide) screenA213700Bound_lt_millionths

theorem screenA213700RiskBound_ceiling : ⌈screenA213700Design.riskBound*10^6⌉ = (19480:ℤ) :=
  screenA213700Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA213700Bound_lt_millionths

end V8.RealModel.ScreenGrid
