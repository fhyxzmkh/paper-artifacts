import V8Math.ScreenOpeningNumerics

open Real Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

namespace V8.RealModel.ScreenGrid

theorem opening_check_200 : OpeningBoxCheck 200 26218 := by
  unfold OpeningBoxCheck
  decide +kernel

theorem opening_probability_at_200 {μ ε : ℝ} (he : ε ≤ 1/2) {p : Measure ℝ}
    (hp : InBand μ ε p) : WorstOpening.openingProbability 2 p < 0.26218 := by
  have h := openingBoxCheck_sound (by decide) opening_check_200 he hp
  norm_num at h ⊢
  exact h

end V8.RealModel.ScreenGrid