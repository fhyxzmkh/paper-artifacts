import V8Math.ScreenA165100Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA165100CutBounds_nonneg :
    0 ≤ screenA165100Parameters.cutBounds.lowMean ∧
    0 ≤ screenA165100Parameters.cutBounds.variance ∧
    0 ≤ screenA165100Parameters.cutBounds.raised ∧
    0 ≤ screenA165100Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA165100Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 126000 24:ℕ)
    let B := (100*widthPenaltyDenominator*24:ℕ)
    let X := screenA165100Parameters.cutBounds.envelope 126000 24
    let D := (101*screenA165100Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*20088:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
