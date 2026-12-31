import V8Math.ScreenB570600Parameters

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

theorem screenB570600CutBounds_nonneg :
    0 ≤ screenB570600Parameters.cutBounds.lowMean ∧
    0 ≤ screenB570600Parameters.cutBounds.variance ∧
    0 ≤ screenB570600Parameters.cutBounds.raised ∧
    0 ≤ screenB570600Parameters.cutBounds.modified := by
  decide +kernel

theorem screenB570600Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 467000 28:ℕ)
    let B := (100*widthPenaltyDenominator*28:ℕ)
    let X := screenB570600Parameters.cutBounds.envelope 467000 28
    let D := (101*screenB570600Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*17463:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid
