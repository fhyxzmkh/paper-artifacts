import V8Math.EdgeCDF
import V8Math.HalfRay

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def rate := p.B/(2*p.v)
def raySet (b : Bool) : Set ℝ := if b then Ioi p.B else Iio (-p.B)

theorem rate_pos : 0 < p.rate := div_pos p.bp (mul_pos (by norm_num) p.vp)

theorem raySet_meas (b : Bool) : MeasurableSet (p.raySet b) := by
  cases b
  · exact measurableSet_Iio
  · exact measurableSet_Ioi

theorem outward {b : Bool} {y x : ℝ} (hy : y ∈ p.raySet b) (hx : x ∈ raySide b y) :
    p.B < |x| ∧ 2*p.B*|x-y| ≤ x^2-y^2 := by
  cases b
  · change y < -p.B at hy
    change x ≤ y at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    exact ⟨by linarith [neg_le_abs x],by nlinarith [mul_nonneg (show 0 ≤ -2*p.B-x-y by linarith) (sub_nonneg.mpr hx)]⟩
  · change p.B < y at hy
    change y < x at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.le)]
    exact ⟨by linarith [le_abs_self x],by nlinarith [mul_nonneg (show 0 ≤ x+y-2*p.B by linarith) (sub_nonneg.mpr hx.le)]⟩

theorem ray_density {b : Bool} {y x : ℝ} (hy : y ∈ p.raySet b) (hx : x ∈ raySide b y) :
    p.g x ≤ p.g y * (rayKernel p.rate y x)^2 := by
  have hv := p.vp
  have hu := (p.outward hy hx).2
  rw [rayKernel,← log_le_log_iff (p.gp _) (mul_pos (p.gp _) (pow_pos (exp_pos _) _)),
    log_mul (p.gp _).ne' (pow_pos (exp_pos _) _).ne',p.log_g,p.log_g,log_pow,log_exp,rate]
  norm_num
  field_simp
  linarith

theorem ray_K {b : Bool} {y : ℝ} (hy : y ∈ p.raySet b) :
    p.K y^2 = (∫ x in raySide b y, p.err x)^2 := by
  have he := setIntegral_congr_fun (μ := volume) (side_meas b y)
    (show EqOn p.diff p.err (raySide b y) from fun x hx =>
      p.diff_outside (p.outward hy hx).1)
  rw [← he]
  cases b
  · rw [p.K_left,neg_sq]
    rfl
  · rw [p.K_right]
    rfl

end Edge

end
end V8.RealModel
