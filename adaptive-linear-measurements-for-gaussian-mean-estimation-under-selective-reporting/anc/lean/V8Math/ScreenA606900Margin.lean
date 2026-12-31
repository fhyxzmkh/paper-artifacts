import V8Math.ScreenA606900Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA606900CutBounds_nonneg :
    0 ≤ screenA606900Parameters.cutBounds.lowMean ∧
    0 ≤ screenA606900Parameters.cutBounds.variance ∧
    0 ≤ screenA606900Parameters.cutBounds.raised ∧
    0 ≤ screenA606900Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA606900Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 497000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenA606900Parameters.cutBounds.envelope 497000 28
    let D := (101*screenA606900Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17352:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
