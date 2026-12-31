import V8Math.ScreenA100000Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA100000CutBounds_nonneg :
    0 ≤ screenA100000Parameters.cutBounds.lowMean ∧
    0 ≤ screenA100000Parameters.cutBounds.variance ∧
    0 ≤ screenA100000Parameters.cutBounds.raised ∧
    0 ≤ screenA100000Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA100000Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 74000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA100000Parameters.cutBounds.envelope 74000 23
    let D := (101*screenA100000Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*21378:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
