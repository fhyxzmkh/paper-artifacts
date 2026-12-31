import V8Math.ScreenA213700Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenA213700CutBounds_nonneg :
    0 ≤ screenA213700Parameters.cutBounds.lowMean ∧
    0 ≤ screenA213700Parameters.cutBounds.variance ∧
    0 ≤ screenA213700Parameters.cutBounds.raised ∧
    0 ≤ screenA213700Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA213700Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 165000 25:ℕ)
    let B := (100*widthPenaltyDenominator*25:ℕ)
    let X := screenA213700Parameters.cutBounds.envelope 165000 25
    let D := (101*screenA213700Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*19480:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
