import V8Math.ScreenA130300Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA130300CutBounds_nonneg :
    0 ≤ screenA130300Parameters.cutBounds.lowMean ∧
    0 ≤ screenA130300Parameters.cutBounds.variance ∧
    0 ≤ screenA130300Parameters.cutBounds.raised ∧
    0 ≤ screenA130300Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA130300Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 98000 23:ℕ)
    let B := (100*widthPenaltyDenominator*23:ℕ)
    let X := screenA130300Parameters.cutBounds.envelope 98000 23
    let D := (101*screenA130300Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*20676:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
