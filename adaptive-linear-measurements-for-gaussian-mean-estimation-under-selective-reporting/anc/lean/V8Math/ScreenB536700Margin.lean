import V8Math.ScreenB536700Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenB536700CutBounds_nonneg :
    0 ≤ screenB536700Parameters.cutBounds.lowMean ∧
    0 ≤ screenB536700Parameters.cutBounds.variance ∧
    0 ≤ screenB536700Parameters.cutBounds.raised ∧
    0 ≤ screenB536700Parameters.cutBounds.modified := by
  decide +kernel

theorem screenB536700Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 439000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenB536700Parameters.cutBounds.envelope 439000 28
    let D := (101*screenB536700Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17577:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
