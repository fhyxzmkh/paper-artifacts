import V8Math.ScreenA482200Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA482200CutBounds_nonneg :
    0 ≤ screenA482200Parameters.cutBounds.lowMean ∧
    0 ≤ screenA482200Parameters.cutBounds.variance ∧
    0 ≤ screenA482200Parameters.cutBounds.raised ∧
    0 ≤ screenA482200Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA482200Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 390000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenA482200Parameters.cutBounds.envelope 390000 28
    let D := (101*screenA482200Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17781:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
