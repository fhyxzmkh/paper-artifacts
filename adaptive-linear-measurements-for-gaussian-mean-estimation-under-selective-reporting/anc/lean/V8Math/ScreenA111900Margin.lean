import V8Math.ScreenA111900Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA111900CutBounds_nonneg :
    0 ≤ screenA111900Parameters.cutBounds.lowMean ∧
    0 ≤ screenA111900Parameters.cutBounds.variance ∧
    0 ≤ screenA111900Parameters.cutBounds.raised ∧
    0 ≤ screenA111900Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA111900Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 83000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA111900Parameters.cutBounds.envelope 83000 23
    let D := (101*screenA111900Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*21075:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
