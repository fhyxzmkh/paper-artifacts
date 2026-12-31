import V8Math.ScreenA106600Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA106600CutBounds_nonneg :
    0 ≤ screenA106600Parameters.cutBounds.lowMean ∧
    0 ≤ screenA106600Parameters.cutBounds.variance ∧
    0 ≤ screenA106600Parameters.cutBounds.raised ∧
    0 ≤ screenA106600Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA106600Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 79000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA106600Parameters.cutBounds.envelope 79000 23
    let D := (101*screenA106600Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*21204:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
