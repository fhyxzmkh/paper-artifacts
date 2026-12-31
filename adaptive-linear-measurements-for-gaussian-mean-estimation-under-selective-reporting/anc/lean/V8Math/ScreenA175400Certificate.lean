import V8Math.ScreenA175400Numeric
import V8Math.ScreenA175400Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Design : CheckedDesign 134000 24 100 92 1900000 :=
  screenA175400Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA175400CutBounds_nonneg.1 screenA175400CutBounds_nonneg.2.1
    screenA175400CutBounds_nonneg.2.2.1 screenA175400CutBounds_nonneg.2.2.2

theorem screenA175400RiskBound_lt : screenA175400Design.riskBound < (19943:ℝ)/10^6 :=
  screenA175400Design.riskBound_lt_millionths (by decide) (by decide) screenA175400Bound_lt_millionths

theorem screenA175400RiskBound_ceiling : ⌈screenA175400Design.riskBound*10^6⌉ = (19943:ℤ) :=
  screenA175400Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA175400Bound_lt_millionths

end V8.RealModel.ScreenGrid
