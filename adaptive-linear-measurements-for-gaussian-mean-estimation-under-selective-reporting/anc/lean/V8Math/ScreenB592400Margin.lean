import V8Math.ScreenB592400Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenB592400CutBounds_nonneg :
    0 ≤ screenB592400Parameters.cutBounds.lowMean ∧
    0 ≤ screenB592400Parameters.cutBounds.variance ∧
    0 ≤ screenB592400Parameters.cutBounds.raised ∧
    0 ≤ screenB592400Parameters.cutBounds.modified := by
  decide +kernel

theorem screenB592400Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 485000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenB592400Parameters.cutBounds.envelope 485000 28
    let D := (101*screenB592400Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17395:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
