import V8Math.ScreenA104000Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA104000CutBounds_nonneg :
    0 ≤ screenA104000Parameters.cutBounds.lowMean ∧
    0 ≤ screenA104000Parameters.cutBounds.variance ∧
    0 ≤ screenA104000Parameters.cutBounds.raised ∧
    0 ≤ screenA104000Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA104000Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 77000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA104000Parameters.cutBounds.envelope 77000 23
    let D := (101*screenA104000Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*21272:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
