import V8Math.ScreenA156000Numeric
import V8Math.ScreenA156000Margin
import V8Math.ScreenBlockDesign
import V8Math.ScreenRiskPrecision
import V8Math.ScreenRiskCeiling

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Design : CheckedDesign 119000 24 100 92 1900000 :=
  screenA156000Block00000_16384.toCheckedDesign rfl rfl rfl rfl inflatedDirectSmallTail_holds (fun i _ => balancedGain100Cap92_eq_node i)
    screenA156000CutBounds_nonneg.1 screenA156000CutBounds_nonneg.2.1
    screenA156000CutBounds_nonneg.2.2.1 screenA156000CutBounds_nonneg.2.2.2

theorem screenA156000RiskBound_lt : screenA156000Design.riskBound < (20225:ℝ)/10^6 :=
  screenA156000Design.riskBound_lt_millionths (by decide) (by decide) screenA156000Bound_lt_millionths

theorem screenA156000RiskBound_ceiling : ⌈screenA156000Design.riskBound*10^6⌉ = (20225:ℤ) :=
  screenA156000Design.riskBound_ceiling_eq (by decide) (by decide) (by decide)
    (by decide +kernel) screenA156000Bound_lt_millionths

end V8.RealModel.ScreenGrid
