import V8Math.EdgeCore

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def k := (∫ y, p.err y)/p.mass
def c := 1-p.k
def diff (y : ℝ) := p.err y-p.k*p.inner y
def f (y : ℝ) := p.g y+p.diff y

theorem k_bound : |p.k| ≤ 131072*p.t*phi p.B/p.B := by
  have he := abs_integral_le_integral_abs.trans p.err_L1.2
  have hn := p.tp
  have hb := p.bp
  have hf := phi_pos p.B
  rw [k,abs_div,abs_of_pos p.mass_pos,div_le_iff₀ p.mass_pos]
  apply he.trans
  have hh := mul_le_mul_of_nonneg_left p.mass_bound.1
    (show 0 ≤ 131072*p.t*phi p.B/p.B by positivity)
  exact le_trans (le_of_eq (by ring)) hh

theorem c_near : |p.c-1| ≤ p.t := by
  rw [c,show 1-p.k-1 = -p.k by ring,abs_neg]
  apply p.k_bound.trans
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left p.small_tail p.tp.le,p.tp]

theorem di : Integrable p.diff := p.err_L1.1.sub (p.ii.const_mul p.k)

theorem dm : Measurable p.diff := p.errc.measurable.sub (p.mi.const_mul p.k)

theorem fi : Integrable p.f := p.gi.add p.di

theorem fm : Measurable p.f := p.gc.measurable.add p.dm

theorem diff_zero : (∫ x, p.diff x) = 0 := by
  unfold diff
  rw [integral_sub p.err_L1.1 (p.ii.const_mul p.k),integral_const_mul]
  change (∫ y, p.err y)-p.k*p.mass = 0
  rw [k,div_mul_cancel₀ _ p.mass_pos.ne',sub_self]

theorem f_one : (∫ x, p.f x) = 1 := by
  unfold f
  rw [integral_add p.gi p.di,p.diff_zero,p.g_one,add_zero]

theorem diff_outside {x : ℝ} (hx : p.B < |x|) : p.diff x = p.err x := by
  have h : x ∉ p.core := not_le.mpr hx
  rw [diff,inner,indicator_of_notMem h,mul_zero,sub_zero]

theorem f_outside {x : ℝ} (hx : p.B < |x|) : p.f x = p.q x := by
  rw [f,p.diff_outside hx,err]
  ring

theorem f_core {x : ℝ} (hx : |x| ≤ p.B) : p.f x = p.c*p.g x := by
  rw [f,diff,p.err_zero hx,inner,indicator_of_mem (show x ∈ p.core from hx),c]
  ring

theorem f_band (x : ℝ) :
    p.f x ∈ Icc ((1-p.ε)*p.base x) ((1+p.ε)*p.base x) := by
  rcases le_or_gt |x| p.B with h|h
  · rw [p.f_core h]
    exact p.scaled_inside h p.c_near
  · rw [p.f_outside h]
    exact p.q_band x

theorem fp (x : ℝ) : 0 < p.f x :=
  lt_of_lt_of_le (mul_pos (by linarith [p.eu]) (p.basep x)) (p.f_band x).1

end Edge

end
end V8.RealModel
