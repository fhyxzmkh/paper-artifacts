import V8Math.EdgeMargin

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def q (y : ℝ) := max ((1-p.ε)*p.base y) (min ((1+p.ε)*p.base y) (p.g y))
def err (y : ℝ) := p.q y-p.g y

theorem qc : Continuous p.q :=
  (continuous_const.mul p.basec).max ((continuous_const.mul p.basec).min p.gc)

theorem errc : Continuous p.err := p.qc.sub p.gc

theorem q_band (y : ℝ) : p.q y ∈ Icc ((1-p.ε)*p.base y) ((1+p.ε)*p.base y) :=
  ⟨le_max_left _ _,max_le (mul_le_mul_of_nonneg_right (by linarith [p.ep]) (p.basep y).le)
    (min_le_left _ _)⟩

theorem qp (y : ℝ) : 0 < p.q y :=
  lt_of_lt_of_le (mul_pos (by linarith [p.eu]) (p.basep y)) (p.q_band y).1

theorem err_zero {y : ℝ} (hy : |y| ≤ p.B) : p.err y = 0 := by
  have h := p.scaled_inside hy (c := 1) (by simpa using p.tp.le)
  rw [one_mul] at h
  rw [err,q,min_eq_right h.2,max_eq_right h.1,sub_self]

theorem log_project {y z : ℝ} (hz : |z| ≤ p.B) :
    |log (p.q y)-log (p.g y)| ≤ |p.ell y-p.ell z| := by
  have hc := p.log_margin hz
  have he := p.ratio y
  by_cases hlo : p.g y < (1-p.ε)*p.base y
  · have hh : p.q y = (1-p.ε)*p.base y :=
      max_eq_left ((min_le_right _ _).trans hlo.le)
    have hp := log_le_log (p.gp y) hlo.le
    rw [hh,abs_of_nonneg (sub_nonneg.mpr hp),
      log_mul (by linarith [p.eu] : 1-p.ε ≠ 0) (p.basep y).ne']
    linarith [hc.1,p.tp,neg_le_abs (p.ell y-p.ell z)]
  by_cases hhi : (1+p.ε)*p.base y < p.g y
  · have hh : p.q y = (1+p.ε)*p.base y := by
      unfold q
      rw [min_eq_left hhi.le,max_eq_right
        (mul_le_mul_of_nonneg_right (by linarith [p.ep]) (p.basep _).le)]
    have hp := log_le_log (p.qp y) (hh.le.trans hhi.le)
    rw [abs_of_nonpos (sub_nonpos.mpr hp),hh,
      log_mul (by linarith [p.ep] : 1+p.ε ≠ 0) (p.basep y).ne']
    linarith [hc.2,p.tp,le_abs_self (p.ell y-p.ell z)]
  rw [q,min_eq_right (le_of_not_gt hhi),max_eq_right (le_of_not_gt hlo),sub_self,abs_zero]
  exact abs_nonneg _

theorem pos_log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (_h : x ≤ y) :
    y-x ≤ y*(log y-log x) := by
  have ht := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne',le_sub_iff_add_le,le_div_iff₀ hy] at ht
  linarith

theorem abs_log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x-y| ≤ max x y * |log x-log y| := by
  rcases le_total x y with ht|ht
  · rw [abs_of_nonpos (sub_nonpos.mpr ht),abs_of_nonpos
      (sub_nonpos.mpr (log_le_log hx ht)),neg_sub,neg_sub,max_eq_right ht]
    exact pos_log_gap hx hy ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht),abs_of_nonneg
      (sub_nonneg.mpr (log_le_log hy ht)),max_eq_left ht]
    exact pos_log_gap hy hx ht

end Edge

end
end V8.RealModel
