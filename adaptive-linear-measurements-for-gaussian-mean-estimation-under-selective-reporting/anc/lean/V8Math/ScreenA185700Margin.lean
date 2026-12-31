import V8Math.ScreenA185700Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA185700CutBounds_nonneg :
    0 ≤ screenA185700Parameters.cutBounds.lowMean ∧
    0 ≤ screenA185700Parameters.cutBounds.variance ∧
    0 ≤ screenA185700Parameters.cutBounds.raised ∧
    0 ≤ screenA185700Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA185700Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 142000 24:ℕ)
    let B := (100*widthPenaltyDenominator*24:ℕ)
    let X := screenA185700Parameters.cutBounds.envelope 142000 24
    let D := (101*screenA185700Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*19810:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
