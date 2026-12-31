import V8Math.ScreenA387000Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA387000CutBounds_nonneg :
    0 ≤ screenA387000Parameters.cutBounds.lowMean ∧
    0 ≤ screenA387000Parameters.cutBounds.variance ∧
    0 ≤ screenA387000Parameters.cutBounds.raised ∧
    0 ≤ screenA387000Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA387000Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 310000 27:ℕ)
    let B := (100*widthPenaltyDenominator*27:ℕ)
    let X := screenA387000Parameters.cutBounds.envelope 310000 27
    let D := (101*screenA387000Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*18211:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
