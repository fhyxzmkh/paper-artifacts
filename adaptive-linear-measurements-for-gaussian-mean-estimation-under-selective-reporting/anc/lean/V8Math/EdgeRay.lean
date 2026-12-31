import V8Math.EdgeProject

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def r (y : ℝ) := p.B*(|y|-p.B)
variable {y : ℝ}

theorem rp (hy : p.B ≤ |y|) : 0 ≤ p.r y := mul_nonneg p.bp.le (sub_nonneg.mpr hy)

theorem ray_lower (_hy : p.B ≤ |y|) : 2*p.r y ≤ y^2-p.B^2 := by
  unfold r
  nlinarith [sq_abs y,sq_nonneg (|y|-p.B)]

theorem ray_upper (hy : p.B ≤ |y|) : y^2-p.B^2 ≤ 2*p.r y+p.r y^2 := by
  have h : |y|-p.B ≤ p.r y := le_mul_of_one_le_left (sub_nonneg.mpr hy) (by linarith [p.big])
  have h' := pow_le_pow_left₀ (sub_nonneg.mpr hy) h 2
  unfold r at *
  nlinarith [sq_abs y]

theorem ray_change (hy : p.B ≤ |y|) {z : ℝ} (hz : |z| = p.B)
    (he : |y-z| = |y|-p.B) :
    |p.ell y-p.ell z| ≤ 3*p.t*(p.r y+p.r y^2) := by
  have hz2 : z^2 = p.B^2 := by rw [← sq_abs z,hz]
  have ha : p.h*|y-z| ≤ p.t*p.r y := by
    rw [he,r,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hy)
    apply le_of_mul_le_mul_right _ p.bp
    rw [mul_assoc,← sq,p.tb]
    exact p.ha
  have hu : p.d/(2*p.v) ≤ p.t := by
    rw [div_le_iff₀ (mul_pos (by norm_num) p.vp)]
    nlinarith [p.dt,p.vl,p.tp]
  have hn : 0 ≤ y^2-p.B^2 := by linarith [p.ray_lower hy,p.rp hy]
  have h0 : 0 ≤ p.d/(2*p.v) := div_nonneg p.dp.le (by linarith [p.vp])
  have hb := mul_le_mul hu (p.ray_upper hy) hn p.tp.le
  have eq : p.ell y-p.ell z = -(p.h*(y-z))-p.d/(2*p.v)*(y^2-p.B^2) := by
    unfold ell
    rw [hz2]
    ring
  rw [eq]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul,abs_of_pos p.hp,abs_of_nonneg (mul_nonneg h0 hn)]
  linarith [mul_nonneg p.tp.le (sq_nonneg (p.r y))]

theorem ray_log (hy : p.B ≤ |y|) :
    |log (p.q y)-log (p.g y)| ≤ 3*p.t*(p.r y+p.r y^2) := by
  have hx : 0 ≤ |y|-p.B := sub_nonneg.mpr hy
  rcases le_total 0 y with h|h
  · have hz : |p.B| = p.B := abs_of_pos p.bp
    rw [abs_of_nonneg h] at hx
    exact (p.log_project hz.le).trans (p.ray_change hy hz
      (by rw [abs_of_nonneg hx,abs_of_nonneg h]))
  · have hz : |-p.B| = p.B := by rw [abs_neg,abs_of_pos p.bp]
    rw [abs_of_nonpos h] at hx
    exact (p.log_project hz.le).trans (p.ray_change hy hz
      (by rw [abs_of_nonpos (by linarith : y- -p.B ≤ 0),abs_of_nonpos h];ring))

end Edge

end
end V8.RealModel
