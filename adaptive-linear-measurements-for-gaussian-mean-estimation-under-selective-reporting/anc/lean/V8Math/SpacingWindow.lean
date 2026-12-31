import V8Math.LogWindow

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit
variable {n : ℕ} {L : ℝ}

theorem tail_window (h : LargeLog n L) : L ≤ tail L ∧ tail L ≤ L+0.01 := by
  unfold tail
  exact ⟨le_add_of_nonneg_right (div_nonneg (by linarith [h.log_high]) h.pos.le),
    add_le_add le_rfl ((div_le_iff₀ h.pos).mpr (by linarith [h.log_low,h.pos]))⟩

theorem spacing_bounds (h : LargeLog n L) :
    0 < spacing L ∧ spacing L ≤ 1/L ∧ spacing L+hZero L ≤ 2/L := by
  have hp := h.pos
  have ht : 3 ≤ √L := Real.le_sqrt_of_sq_le (by linarith [h.big])
  have hu : spacing L ≤ 1/L := by
    rw [spacing,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_left ht hp.le]
  refine ⟨by unfold spacing;positivity,hu,?_⟩
  rw [show 2/L = 1/L+1/L by ring]
  exact add_le_add hu (sign_window h).2.1

theorem spacing_sq (h : LargeLog n L) : spacing L^2 = 9/L^3 := by
  rw [spacing,div_pow,mul_pow,Real.sq_sqrt h.pos.le]
  ring

theorem slack_sq (h : LargeLog n L) : slack L^2 = 576/L := by
  rw [slack,div_pow,Real.sq_sqrt h.pos.le]
  norm_num

theorem slack_range (h : LargeLog n L) : slack L ∈ Icc (0:ℝ) 1 := by
  have hp := Real.sqrt_pos_of_pos h.pos
  rw [slack,mem_Icc,div_le_iff₀ hp]
  exact ⟨by positivity,by rw [one_mul];exact Real.le_sqrt_of_sq_le (by linarith [h.big])⟩

theorem spacing_tilt (h : LargeLog n L) :
    Real.exp ((2*spacing L)*(tail L+2*spacing L/2)) ≤ 1+slack L := by
  have hp := h.pos
  have hr := Real.sqrt_pos_of_pos hp
  have hh := spacing_bounds h
  have he : tail L+2*spacing L/2 ≤ 2*L := by
    have ht : 1/L ≤ 1 := (div_le_one hp).mpr (by linarith [h.big])
    linarith [hh.2.1,(tail_window h).2,h.big]
  have ht := mul_le_mul_of_nonneg_left he (by linarith [hh.1] : 0 ≤ 2*spacing L)
  rw [show 2*spacing L*(2*L) = slack L/2 by unfold spacing slack;field_simp;ring] at ht
  obtain ⟨ha,hb⟩ := slack_range h
  refine (Real.exp_le_exp.mpr ht).trans
    ((Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem rareCut_bounds (h : LargeLog n L) : rareCut n L ∈ Ioc (0:ℝ) 1 := by
  rw [rareCut,bN,h.size]
  have he : 8*L+2 ≤ L^2/2 := by nlinarith [h.big]
  have hl : (4:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have ht := Real.exp_le_exp.mpr he
  rw [Real.exp_add] at ht
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_one (Real.exp_pos _),mul_comm]
  exact (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans ht

theorem bN_range (h : LargeLog n L) : bN n L ∈ Ioc (0:ℝ) (1/2) := by
  have hh := rareCut_bounds h
  rw [rareCut,mem_Ioc] at hh
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

end PrivateBit

end
end V8.RealModel
