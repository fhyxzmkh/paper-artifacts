import V8Math.ScreenA125000Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA125000CutBounds_nonneg :
    0 ≤ screenA125000Parameters.cutBounds.lowMean ∧
    0 ≤ screenA125000Parameters.cutBounds.variance ∧
    0 ≤ screenA125000Parameters.cutBounds.raised ∧
    0 ≤ screenA125000Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA125000Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 94000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA125000Parameters.cutBounds.envelope 94000 23
    let D := (101*screenA125000Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*20781:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
