import V8Math.EdgeBias

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

theorem u_small : |p.u| ≤ 3*p.ε/p.B := by
  have hb := p.bp
  have he := p.ep
  have hx : 19*p.ε/p.B^3 ≤ p.ε/p.B := by
    field_simp
    nlinarith [p.big]
  have hm := p.location_close.trans hx
  have ha := div_le_div_of_nonneg_right p.ae hb.le
  have ht := (abs_le.mp hm)
  have h1 : 0 < p.a/p.B := div_pos p.ap hb
  have h2 : 2*p.ε/p.B = 2*(p.ε/p.B) := by ring
  rw [show 3*p.ε/p.B = 3*(p.ε/p.B) by ring,abs_le]
  constructor <;> linarith [ht.1,ht.2]

theorem u_sq_low : p.a^2/p.B^2 - 76*p.ε^2/p.B^4 ≤ p.u^2 := by
  have h := (abs_le.mp p.location_close).1
  have ha := div_le_div_of_nonneg_right p.ae p.bp.le
  have he := p.ep
  have hb := p.bp
  have h1 := mul_le_mul_of_nonneg_left h (div_pos p.ap hb).le
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 19*p.ε/p.B^3 by positivity)
  rw [← div_pow,show 76*p.ε^2/p.B^4 = 2*(2*p.ε/p.B)*(19*p.ε/p.B^3) by ring]
  linarith only [h1,h2,sq_nonneg (p.u-p.a/p.B)]

theorem u_sq_high : p.u^2 ≤ 9*p.ε^2/p.B^2 := by
  have hh := sq_le_sq.mpr (p.u_small.trans (le_abs_self _))
  exact hh.trans_eq (by ring)

theorem lower_adjustment {η C : ℝ} (hp : 0 ≤ η) (hu : η ≤ C/p.B^2) :
    p.a^2/p.B^2-(76+18*C)*p.ε^2/p.B^4 ≤ p.u^2*(1-2*η) := by
  have h := mul_le_mul p.u_sq_high hu hp (by positivity)
  rw [show 9*p.ε^2/p.B^2*(C/p.B^2) = 9*C*p.ε^2/p.B^4 by ring] at h
  rw [show (76+18*C)*p.ε^2/p.B^4 = 76*p.ε^2/p.B^4 + 2*(9*C*p.ε^2/p.B^4) by ring]
  linarith only [h,p.u_sq_low]

end Edge

end
end V8.RealModel
