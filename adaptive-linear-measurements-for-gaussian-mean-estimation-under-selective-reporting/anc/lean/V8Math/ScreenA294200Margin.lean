import V8Math.ScreenA294200Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA294200CutBounds_nonneg :
    0 ≤ screenA294200Parameters.cutBounds.lowMean ∧
    0 ≤ screenA294200Parameters.cutBounds.variance ∧
    0 ≤ screenA294200Parameters.cutBounds.raised ∧
    0 ≤ screenA294200Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA294200Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 230000 26:ℕ)
    let B := (100*widthPenaltyDenominator*26:ℕ)
    let X := screenA294200Parameters.cutBounds.envelope 230000 26
    let D := (101*screenA294200Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*18781:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
