import V8Math.ScreenB577900Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenB577900CutBounds_nonneg :
    0 ≤ screenB577900Parameters.cutBounds.lowMean ∧
    0 ≤ screenB577900Parameters.cutBounds.variance ∧
    0 ≤ screenB577900Parameters.cutBounds.raised ∧
    0 ≤ screenB577900Parameters.cutBounds.modified := by
  decide +kernel

theorem screenB577900Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 473000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenB577900Parameters.cutBounds.envelope 473000 28
    let D := (101*screenB577900Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17440:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
