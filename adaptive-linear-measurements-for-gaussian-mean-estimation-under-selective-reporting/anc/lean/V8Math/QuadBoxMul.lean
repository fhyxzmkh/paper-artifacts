import V8Math.QuadBox

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck

theorem corners {l u p q x y : ℝ} (hx : l ≤ x ∧ x ≤ u) (hy : p ≤ y ∧ y ≤ q) :
    min (min (l*p) (l*q)) (min (u*p) (u*q)) ≤ x*y ∧
    x*y ≤ max (max (l*p) (l*q)) (max (u*p) (u*q)) := by
  have hl (z : ℝ) : min (z*p) (z*q) ≤ z*y ∧ z*y ≤ max (z*p) (z*q) := by
    rcases le_total 0 z with h|h
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hy.1 h),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 h)⟩
    exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hy.2 h),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 h)⟩
  rcases le_total 0 y with h|h
  · exact ⟨min_le_of_left_le ((hl l).1.trans (mul_le_mul_of_nonneg_right hx.1 h)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hx.2 h).trans (hl u).2)⟩
  exact ⟨min_le_of_right_le ((hl u).1.trans (mul_le_mul_of_nonpos_right hx.2 h)),
    le_max_of_le_left ((mul_le_mul_of_nonpos_right hx.1 h).trans (hl l).2)⟩

variable {a b : Box} {x y : ℝ}

theorem Box.Holds.mul (h : a.Holds x) (k : b.Holds y) : (a*b).Holds (x*y) := by
  have hv : (a.product b).Holds (x*y*S) := by
    rw [Box.Holds,show x*y*S*S=x*S*(y*S) by ring]
    simp only [Box.product,Int.cast_min,Int.cast_max,Int.cast_mul]
    exact corners h k
  have he := hv.divNat S_pos
  rw [mul_div_cancel_right₀ _ grid_pos.ne'] at he
  exact he

def Box.sq (a : Box) := a*a

theorem Box.Holds.sq (h : a.Holds x) : a.sq.Holds (x^2) := by
  rw [pow_two];exact h.mul h

def Box.widen (a : Box) (d : ℤ) : Box := ⟨a.lo-d,a.hi+d⟩

theorem Box.Holds.widen (h : a.Holds x) {d : ℤ}
    (hy : |y-x| ≤ (d:ℝ)/S) : (a.widen d).Holds y := by
  rw [le_div_iff₀ grid_pos,← abs_of_pos grid_pos,← abs_mul,abs_le,sub_mul] at hy
  simp only [Box.Holds,Box.widen,Int.cast_add,Int.cast_sub]
  constructor <;> linarith only [h.1,h.2,hy.1,hy.2]

theorem Box.Holds.width (h : a.Holds x) :
    |x-(a.lo:ℝ)/S| ≤ (↑(a.hi-a.lo):ℝ)/S := by
  rw [le_div_iff₀ grid_pos,← abs_of_pos grid_pos,← abs_mul,sub_mul,abs_of_pos grid_pos,
    div_mul_cancel₀ _ grid_pos.ne',Int.cast_sub]
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact sub_le_sub h.2 le_rfl

end QuadCheck

end
end V8.RealModel
