import V8Math.ScreenA102700Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA102700CutBounds_nonneg :
    0 ≤ screenA102700Parameters.cutBounds.lowMean ∧
    0 ≤ screenA102700Parameters.cutBounds.variance ∧
    0 ≤ screenA102700Parameters.cutBounds.raised ∧
    0 ≤ screenA102700Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA102700Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 76000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA102700Parameters.cutBounds.envelope 76000 23
    let D := (101*screenA102700Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*21307:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
