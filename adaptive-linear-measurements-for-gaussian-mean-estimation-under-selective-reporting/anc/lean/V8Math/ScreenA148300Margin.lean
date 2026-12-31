import V8Math.ScreenA148300Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA148300CutBounds_nonneg :
    0 ≤ screenA148300Parameters.cutBounds.lowMean ∧
    0 ≤ screenA148300Parameters.cutBounds.variance ∧
    0 ≤ screenA148300Parameters.cutBounds.raised ∧
    0 ≤ screenA148300Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA148300Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 113000 24:ℕ)
    let B := (100*widthPenaltyDenominator*24:ℕ)
    let X := screenA148300Parameters.cutBounds.envelope 113000 24
    let D := (101*screenA148300Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*20351:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
