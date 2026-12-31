import V8Math.ScreenB585100Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenB585100CutBounds_nonneg :
    0 ≤ screenB585100Parameters.cutBounds.lowMean ∧
    0 ≤ screenB585100Parameters.cutBounds.variance ∧
    0 ≤ screenB585100Parameters.cutBounds.raised ∧
    0 ≤ screenB585100Parameters.cutBounds.modified := by
  decide +kernel

theorem screenB585100Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 479000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenB585100Parameters.cutBounds.envelope 479000 28
    let D := (101*screenB585100Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17418:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
