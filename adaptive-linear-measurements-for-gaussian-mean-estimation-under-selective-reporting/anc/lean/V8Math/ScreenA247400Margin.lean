import V8Math.ScreenA247400Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA247400CutBounds_nonneg :
    0 ≤ screenA247400Parameters.cutBounds.lowMean ∧
    0 ≤ screenA247400Parameters.cutBounds.variance ∧
    0 ≤ screenA247400Parameters.cutBounds.raised ∧
    0 ≤ screenA247400Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA247400Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 193000 26:ℕ)
    let B := (100*widthPenaltyDenominator*26:ℕ)
    let X := screenA247400Parameters.cutBounds.envelope 193000 26
    let D := (101*screenA247400Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*19151:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
