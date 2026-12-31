import V8Math.ScreenA142000Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA142000CutBounds_nonneg :
    0 ≤ screenA142000Parameters.cutBounds.lowMean ∧
    0 ≤ screenA142000Parameters.cutBounds.variance ∧
    0 ≤ screenA142000Parameters.cutBounds.raised ∧
    0 ≤ screenA142000Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA142000Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 107000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA142000Parameters.cutBounds.envelope 107000 23
    let D := (101*screenA142000Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*20459:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
