import V8Math.ScreenA230300Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA230300CutBounds_nonneg :
    0 ≤ screenA230300Parameters.cutBounds.lowMean ∧
    0 ≤ screenA230300Parameters.cutBounds.variance ∧
    0 ≤ screenA230300Parameters.cutBounds.raised ∧
    0 ≤ screenA230300Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA230300Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 178000 25:ℕ)
    let B := (100*widthPenaltyDenominator*25:ℕ)
    let X := screenA230300Parameters.cutBounds.envelope 178000 25
    let D := (101*screenA230300Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*19314:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
