import V8Math.ScreenA322300Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA322300CutBounds_nonneg :
    0 ≤ screenA322300Parameters.cutBounds.lowMean ∧
    0 ≤ screenA322300Parameters.cutBounds.variance ∧
    0 ≤ screenA322300Parameters.cutBounds.raised ∧
    0 ≤ screenA322300Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA322300Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 255000 26:ℕ)
    let B := (100*widthPenaltyDenominator*26:ℕ)
    let X := screenA322300Parameters.cutBounds.envelope 255000 26
    let D := (101*screenA322300Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*18584:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
