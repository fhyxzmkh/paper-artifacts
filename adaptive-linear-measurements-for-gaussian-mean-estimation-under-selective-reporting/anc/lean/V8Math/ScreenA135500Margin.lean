import V8Math.ScreenA135500Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA135500CutBounds_nonneg :
    0 ≤ screenA135500Parameters.cutBounds.lowMean ∧
    0 ≤ screenA135500Parameters.cutBounds.variance ∧
    0 ≤ screenA135500Parameters.cutBounds.raised ∧
    0 ≤ screenA135500Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA135500Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 102000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA135500Parameters.cutBounds.envelope 102000 23
    let D := (101*screenA135500Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*20577:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
