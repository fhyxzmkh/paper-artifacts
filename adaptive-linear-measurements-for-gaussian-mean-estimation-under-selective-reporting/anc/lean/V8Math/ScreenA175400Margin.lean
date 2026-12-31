import V8Math.ScreenA175400Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA175400CutBounds_nonneg :
    0 ≤ screenA175400Parameters.cutBounds.lowMean ∧
    0 ≤ screenA175400Parameters.cutBounds.variance ∧
    0 ≤ screenA175400Parameters.cutBounds.raised ∧
    0 ≤ screenA175400Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA175400Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 134000 24:ℕ)
    let B := (100*widthPenaltyDenominator*24:ℕ)
    let X := screenA175400Parameters.cutBounds.envelope 134000 24
    let D := (101*screenA175400Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*19943:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
