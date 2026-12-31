import V8Math.ScreenA156000Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA156000CutBounds_nonneg :
    0 ≤ screenA156000Parameters.cutBounds.lowMean ∧
    0 ≤ screenA156000Parameters.cutBounds.variance ∧
    0 ≤ screenA156000Parameters.cutBounds.raised ∧
    0 ≤ screenA156000Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA156000Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 119000 24:ℕ)
    let B := (100*widthPenaltyDenominator*24:ℕ)
    let X := screenA156000Parameters.cutBounds.envelope 119000 24
    let D := (101*screenA156000Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*20225:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
