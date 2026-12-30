import Paper.GaussianMomentParity
import Paper.GaussianMomentTarget

set_option autoImplicit false

namespace Paper

theorem gaussianMomentValue_adjacent_orders {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : Odd k) :
    gaussianMomentValue ε k = gaussianMomentValue ε (k+1) ∧
      gaussianMomentValue ε (k+2) < gaussianMomentValue ε (k+1) := by
  simp only [gaussianMomentValue_eq_capacity hε.le]
  obtain ⟨hEq,hLt⟩ := gaussianMomentCapacity_adjacent_orders hk (Real.one_lt_exp_iff.mpr hε)
  exact ⟨hEq,hLt.trans_eq hEq⟩

end Paper
