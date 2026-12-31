import V8Math.ScreenB541500Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenB541500CutBounds_nonneg :
    0 ≤ screenB541500Parameters.cutBounds.lowMean ∧
    0 ≤ screenB541500Parameters.cutBounds.variance ∧
    0 ≤ screenB541500Parameters.cutBounds.raised ∧
    0 ≤ screenB541500Parameters.cutBounds.modified := by
  decide +kernel

theorem screenB541500Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 443000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenB541500Parameters.cutBounds.envelope 443000 28
    let D := (101*screenB541500Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17560:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
