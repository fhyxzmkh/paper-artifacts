import V8Math.ScaleTails

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem LargeLog.mills_upper {n : ℕ} {L x : ℝ} (h : LargeLog n L) :
    x*(n*Q x) ≤ Real.exp (L*(L-x)) := by
  have he : phi x ≤ Real.exp (-x^2/2) := by
    rw [phi_eq]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (show stdPeak ≤ 1 by linarith [peak_interval.2])
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ((mills x).trans he) h.npos.le).trans
  rw [h.size,← Real.exp_add,Real.exp_le_exp]
  nlinarith [sq_nonneg (L-x)]

namespace PrivateBit
variable {n : ℕ} {L : ℝ}

theorem linear_floor (h : LargeLog n L) : 2*L-13 ≤ 2*B L-6*Real.log 3 := by
  linarith [(B_bounds h).1,Real.log_three_lt_d9]

theorem growth_factor (h : LargeLog n L) :
    1 ≤ Real.exp (2*B L-6*Real.log 3) := by
  rw [Real.one_le_exp_iff]
  linarith [linear_floor h,h.big]

theorem exp_large : 4000000 ≤ Real.exp 47 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show 2 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 23
  rw [← Real.exp_natCast_mul] at he
  exact (show (4000000:ℝ) ≤ 2^23 by norm_num).trans
    (he.trans (Real.exp_le_exp.mpr (by norm_num)))

theorem z_mass (h : LargeLog n L) :
    n*Q (zStar L) ≤ Real.exp (2*B L-6*Real.log 3)*(0.0000005*L) := by
  have hp := h.pos
  have hs : L/2 ≤ zStar L := by linarith [(z_window h).1,h.big]
  have ht := h.mills_upper (x := zStar L)
  have he : L*(L-zStar L) = 2*L-60 + (2:ℕ)*Real.log L := by
    unfold zStar
    push_cast
    field_simp
    ring
  rw [he,Real.exp_add,Real.exp_natCast_mul,Real.exp_log hp] at ht
  have hl := (mul_le_mul_of_nonneg_right hs (mul_nonneg h.npos.le (Q_pos _).le)).trans ht
  have hk : 4000000*Real.exp (2*L-60) ≤ Real.exp (2*B L-6*Real.log 3) := by
    apply (mul_le_mul_of_nonneg_right exp_large (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [linear_floor h]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hl,mul_le_mul_of_nonneg_right hk (sq_nonneg L)]

theorem eta_slack (h : LargeLog n L) :
    2*eta n L ≤ smallLimit n L ∧
    0.0000005*L ≤ n*(smallLimit n L - 2*eta n L) := by
  have hp := h.pos
  have hn := h.npos
  have hh : 1/L^6 ≤ 0.01 := by
    have hk := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith [h.big] : 10 ≤ L) 6
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : n*smallLimit n L = 0.000001*L := by rw [smallLimit,mul_div_cancel₀ _ hn.ne']
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith only [he,eta_small h,hh,h.big]
  · linarith only [he,eta_small h,hh,h.big]

theorem z_mass_final (h : LargeLog n L) : Q (zStar L) ≤
    Real.exp (2*B L-6*Real.log 3)*(smallLimit n L - 2*eta n L) := by
  apply le_of_mul_le_mul_left _ h.npos
  rw [mul_left_comm (n:ℝ)]
  exact (z_mass h).trans (mul_le_mul_of_nonneg_left (eta_slack h).2 (Real.exp_pos _).le)

theorem z_error_final (h : LargeLog n L) : 4*eta n L*L^2 ≤
    Real.exp (2*B L-6*Real.log 3)*(smallLimit n L - 2*eta n L) := by
  have hp := h.pos
  apply le_trans _ (le_mul_of_one_le_left (sub_nonneg.mpr (eta_slack h).1) (growth_factor h))
  apply le_of_mul_le_mul_left _ h.npos
  apply le_trans _ (eta_slack h).2
  have he := mul_le_mul_of_nonneg_right (eta_small h) (sq_nonneg L)
  have hh : 1/L^6*L^2 ≤ 0.01 := by
    have hk := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith [h.big] : 10 ≤ L) 4
    rw [show 1/L^6*L^2 = 1/L^4 by field_simp,div_le_iff₀ (by positivity)]
    linarith
  linarith only [he,hh,h.big]

end PrivateBit

end
end V8.RealModel
