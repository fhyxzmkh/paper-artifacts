import V8Math.ScreenA353500Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA353500CutBounds_nonneg :
    0 ≤ screenA353500Parameters.cutBounds.lowMean ∧
    0 ≤ screenA353500Parameters.cutBounds.variance ∧
    0 ≤ screenA353500Parameters.cutBounds.raised ∧
    0 ≤ screenA353500Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA353500Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 280000 26:ℕ)
    let B := (100*widthPenaltyDenominator*26:ℕ)
    let X := screenA353500Parameters.cutBounds.envelope 280000 26
    let D := (101*screenA353500Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*18397:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
