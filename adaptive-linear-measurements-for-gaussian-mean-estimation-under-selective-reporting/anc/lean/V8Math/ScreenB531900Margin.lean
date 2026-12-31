import V8Math.ScreenB531900Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenB531900CutBounds_nonneg :
    0 ≤ screenB531900Parameters.cutBounds.lowMean ∧
    0 ≤ screenB531900Parameters.cutBounds.variance ∧
    0 ≤ screenB531900Parameters.cutBounds.raised ∧
    0 ≤ screenB531900Parameters.cutBounds.modified := by
  decide +kernel

theorem screenB531900Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 435000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenB531900Parameters.cutBounds.envelope 435000 28
    let D := (101*screenB531900Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17594:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
