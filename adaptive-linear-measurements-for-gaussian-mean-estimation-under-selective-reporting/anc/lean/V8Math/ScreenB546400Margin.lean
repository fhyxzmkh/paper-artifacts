import V8Math.ScreenB546400Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenB546400CutBounds_nonneg :
    0 ≤ screenB546400Parameters.cutBounds.lowMean ∧
    0 ≤ screenB546400Parameters.cutBounds.variance ∧
    0 ≤ screenB546400Parameters.cutBounds.raised ∧
    0 ≤ screenB546400Parameters.cutBounds.modified := by
  decide +kernel

theorem screenB546400Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 447000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenB546400Parameters.cutBounds.envelope 447000 28
    let D := (101*screenB546400Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17543:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
