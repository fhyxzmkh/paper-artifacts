import V8Math.SpacingWindow

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem normal_exp_upper {x : ℝ} (hx : 1 ≤ x) : Q x ≤ Real.exp (-x^2/2) := by
  refine (le_mul_of_one_le_left (Q_pos x).le hx).trans ((mills x).trans ?_)
  rw [phi_eq]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (show stdPeak ≤ 1 by linarith [peak_interval.2])

theorem LargeLog.normal_upper {n : ℕ} {L x : ℝ} (h : LargeLog n L) (hx : 1 ≤ x) :
    n*Q x ≤ Real.exp (L*(L-x)) := by
  refine (mul_le_mul_of_nonneg_left (normal_exp_upper hx) h.npos.le).trans ?_
  rw [h.size,← Real.exp_add,Real.exp_le_exp]
  nlinarith [sq_nonneg (L-x)]

theorem LargeLog.log_power {n : ℕ} {L : ℝ} (h : LargeLog n L) (k : ℕ) :
    Real.exp (-(k:ℝ)*Real.log L) = 1/L^k := by
  rw [neg_mul,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log h.pos,one_div]

namespace PrivateBit

variable {n : ℕ} {L : ℝ}

theorem tail_small (h : LargeLog n L) : n*Q (tail L) ≤ 1/L^6 := by
  apply (h.normal_upper (show 1 ≤ tail L by linarith [h.big,(tail_window h).1])).trans
  rw [← h.log_power,Real.exp_le_exp,tail,Nat.cast_ofNat]
  have hp := h.pos
  apply le_of_eq
  field_simp
  ring

theorem eta_small (h : LargeLog n L) : n*eta n L ≤ 1/L^6 := by
  have hp := h.pos
  have hn := h.npos
  have hr : (4:ℝ) ≤ Real.exp 3 := by
    linarith [Real.add_one_le_exp 3]
  have ht := normal_exp_upper (show 1 ≤ L/8 by linarith [h.big])
  rw [eta,rareCut,bN,show (n:ℝ)*(4*(Real.exp (8*L)/n)*Q (L/8)) =
    4*Real.exp (8*L)*Q (L/8) by field_simp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le)
    ht (Q_pos _).le (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← h.log_power,Real.exp_le_exp,Nat.cast_ofNat]
  nlinarith [h.big,h.log_low]

theorem moderate_tail (h : LargeLog n L) :
    n*Q (root (delta L)) ≤ Real.exp (3*L) := by
  have he : root (delta L) = B L-delta L/2 := by
    have hh : Real.log 3/delta L = B L :=
      (div_eq_iff (delta_small h).1.ne').mpr (by rw [mul_comm,delta_B h])
    rw [root,hh]
  have hs : L-3 ≤ root (delta L) := by
    rw [he]
    linarith [(B_bounds h).1,(delta_small h).2]
  apply (h.normal_upper (show 1 ≤ root (delta L) by linarith [h.big])).trans
  rw [Real.exp_le_exp,mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) h.pos.le

theorem moderate_small (h : LargeLog n L) :
    n*(Q (root (delta L))^2/bN n L) ≤ 1/L^6 := by
  have hp := h.npos
  rw [bN,show (n:ℝ)*(Q (root (delta L))^2/(Real.exp (8*L)/n)) =
    (n*Q (root (delta L)))^2/Real.exp (8*L) by field_simp]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg hp.le (Q_pos _).le) (moderate_tail h) 2) (Real.exp_pos _).le).trans ?_
  rw [sq,← Real.exp_add,← Real.exp_sub,← h.log_power,Real.exp_le_exp,Nat.cast_ofNat]
  linarith [h.log_low,h.big]

end PrivateBit

end
end V8.RealModel
