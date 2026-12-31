import V8Math.ScreenA121100Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA121100CutBounds_nonneg :
    0 ≤ screenA121100Parameters.cutBounds.lowMean ∧
    0 ≤ screenA121100Parameters.cutBounds.variance ∧
    0 ≤ screenA121100Parameters.cutBounds.raised ∧
    0 ≤ screenA121100Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA121100Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 91000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA121100Parameters.cutBounds.envelope 91000 23
    let D := (101*screenA121100Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*20864:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
