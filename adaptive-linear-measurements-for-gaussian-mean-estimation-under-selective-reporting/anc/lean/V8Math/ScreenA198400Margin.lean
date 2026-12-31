import V8Math.ScreenA198400Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA198400CutBounds_nonneg :
    0 ≤ screenA198400Parameters.cutBounds.lowMean ∧
    0 ≤ screenA198400Parameters.cutBounds.variance ∧
    0 ≤ screenA198400Parameters.cutBounds.raised ∧
    0 ≤ screenA198400Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA198400Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 153000 25:ℕ)
    let B := (100*widthPenaltyDenominator*25:ℕ)
    let X := screenA198400Parameters.cutBounds.envelope 153000 25
    let D := (101*screenA198400Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*19651:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
