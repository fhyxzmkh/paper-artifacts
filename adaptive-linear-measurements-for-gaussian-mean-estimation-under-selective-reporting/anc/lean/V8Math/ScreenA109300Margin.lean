import V8Math.ScreenA109300Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA109300CutBounds_nonneg :
    0 ≤ screenA109300Parameters.cutBounds.lowMean ∧
    0 ≤ screenA109300Parameters.cutBounds.variance ∧
    0 ≤ screenA109300Parameters.cutBounds.raised ∧
    0 ≤ screenA109300Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA109300Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 81000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA109300Parameters.cutBounds.envelope 81000 23
    let D := (101*screenA109300Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*21138:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
