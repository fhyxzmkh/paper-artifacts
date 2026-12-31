import V8Math.ScreenA118500Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA118500CutBounds_nonneg :
    0 ≤ screenA118500Parameters.cutBounds.lowMean ∧
    0 ≤ screenA118500Parameters.cutBounds.variance ∧
    0 ≤ screenA118500Parameters.cutBounds.raised ∧
    0 ≤ screenA118500Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA118500Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 88000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA118500Parameters.cutBounds.envelope 88000 23
    let D := (101*screenA118500Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*20924:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
