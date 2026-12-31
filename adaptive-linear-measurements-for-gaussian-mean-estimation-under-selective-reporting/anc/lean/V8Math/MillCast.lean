import V8Math.MillCheck

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace MillCheck

theorem unit_limits : (0:ℝ) < lo ∧ (lo:ℝ) ≤ millUnit^2 ∧ millUnit^2 ≤ (hi:ℝ) := by
  unfold lo hi
  push_cast
  exact ⟨by norm_num,millUnit_sq⟩

theorem D_cast (k : ℕ) : (D k : ℝ) = millWidth k := by
  unfold D millWidth;push_cast;rfl

theorem J_cast (k : ℕ) : (J k : ℝ) = millJ (millWidth k) := by
  unfold J millJ;push_cast;rw [D_cast]

variable {k : ℕ}

theorem Y_lower (hk : k ≤ 100) : millY 0.012 (millWidth k) ≤ (Y k : ℝ) := by
  have hd := mill_width_pos hk
  have hm : 0 ≤ 2/3-millWidth k^2/15 := by nlinarith [hd.1,hd.2]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right biasUnit_bounds.2.2.1 hd.1.le) hm
  have ht := mul_le_mul_of_nonneg_right unit_limits.2.1 (sq_nonneg (millJ (millWidth k)))
  unfold Y millY millQ
  push_cast
  rw [D_cast,J_cast]
  unfold millUnit at ht
  linarith only [ht,hh]

theorem Y_range (hk : k ≤ 100) : (Y k : ℝ) ∈ Icc (0:ℝ) 0.00015 := by
  have hd := mill_width_pos hk
  refine ⟨(mill_small_y hd).1.trans (Y_lower hk),?_⟩
  have hm : 0 ≤ 2/3-millWidth k^2/15 := by nlinarith [hd.1,hd.2]
  unfold Y
  push_cast
  rw [D_cast,J_cast]
  linarith only [mul_nonneg hd.1.le hm,mul_nonneg unit_limits.1.le (sq_nonneg (millJ (millWidth k)))]

theorem B_bounds (hk : k ≤ 100) :
    millB (millWidth k) ≤ (B k : ℝ) ∧ 0 < 1-(hi:ℝ)-(B k : ℝ) := by
  have hy := Y_range hk
  have hh := mul_le_mul unit_limits.2.2 (Y_lower hk) (mill_small_y (mill_width_pos hk)).1
    (le_trans (sq_nonneg _) unit_limits.2.2)
  unfold B millB
  push_cast
  constructor
  · linarith only [hh]
  unfold hi
  push_cast
  linarith only [hy.2]

theorem F_bound (hk : k ≤ 100) : millF (millWidth k) ≤ (F k : ℝ) := by
  have hb : capBiasUnit ≤ 0.798 := by nlinarith [biasUnit_bounds.2.1]
  unfold F millF
  push_cast
  rw [D_cast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    (mul_nonneg (mill_width_pos hk).1.le (by norm_num))

end MillCheck

end
end V8.RealModel
