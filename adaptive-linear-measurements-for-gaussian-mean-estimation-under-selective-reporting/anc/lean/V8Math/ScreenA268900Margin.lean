import V8Math.ScreenA268900Parameters

set_option autoImplicit false
namespace V8.RealModel.ScreenGrid

theorem screenA268900CutBounds_nonneg :
    0 ≤ screenA268900Parameters.cutBounds.lowMean ∧
    0 ≤ screenA268900Parameters.cutBounds.variance ∧
    0 ≤ screenA268900Parameters.cutBounds.raised ∧
    0 ≤ screenA268900Parameters.cutBounds.modified := by
  decide +kernel

theorem screenA268900Bound_lt_millionths :
    let A := (100*roundedEnvelopeDenominator 210000 26:ℕ)
    let B := (100*widthPenaltyDenominator*26:ℕ)
    let X := screenA268900Parameters.cutBounds.envelope 210000 26
    let D := (101*screenA268900Parameters.widthCap:ℕ)
    X*B*10^7+(D:ℤ)*A*10^7+(A:ℤ)*B < (10*18970:ℤ)*A*B := by
  decide +kernel

end V8.RealModel.ScreenGrid

