import V8Math.RareDistance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Encoder

variable {n : ℕ} {b u d h r t T w : ℝ} {f : Encoder}

/-- A nonasymptotic four-location inequality. The upper limit on the
    distance of two reference experiments depends only on the excess
    probability at u, even when the common baseline is much larger. -/
theorem small_excess_bound (n : ℕ) (hb : b ∈ Ioc (0:ℝ) 1)
    (hf : ∀ z ∈ Icc (-1:ℝ) 1, f.meanBit z < b/4)
    (hu : u ∈ Icc (-1:ℝ) 1) (ha : u-d ≥ -1) (hz : u+d ≤ 1)
    (ht : 0 ≤ t) (hd : Real.exp (d*(t+d/2)) ≤ 1.5)
    (hT : 0 ≤ T) (h₀ : 0 ≤ h) (hh : Real.exp (h*(T+h/2)) ≤ √3)
    (hr : 0 ≤ r) (hs : r+h ≤ d) (hw : 0 ≤ w)
    (he : Real.exp ((2*r)*(T+(2*r)/2)) ≤ 1+w) :
    f.Blocks n (h^2+r^2*(1-n*(4*(w^2*((1+w)*(f.excess b).meanBit u+Q T)+Q T)))-
      4*n*(b*Q t+Q T)) := by
  have hl : |u-r-u|+h ≤ d := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hr];exact hs
  have hk : |u+r-u|+h ≤ d := by rw [add_sub_cancel_left,abs_of_nonneg hr];exact hs
  have h₁ := reference_hidden hb hf ht hd hT h₀ hh hu hl ha hz
  have h₂ := reference_hidden hb hf ht hd hT h₀ hh hu hk ha hz
  have hi := reference_range hb (hf _ hu) (hf (u-r) ⟨by linarith,by linarith⟩)
  have hj := reference_range hb (hf _ hu) (hf (u+r) ⟨by linarith,by linarith⟩)
  have hc := reference_distance hi hj hT hw
    (by rw [abs_le];constructor <;> linarith) (by rw [abs_le];constructor <;> linarith)
    (by rw [abs_le];constructor <;> linarith) he
  have hm := four_locations (add_nonneg (mul_nonneg hb.1.le (Q_pos t).le) (Q_pos T).le) h₁ h₂ n
  rw [show (u+r-(u-r))/2 = r by ring] at hm
  exact hm.mono (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))) (sq_nonneg _))) le_rfl)

end Encoder

end
end V8.RealModel
