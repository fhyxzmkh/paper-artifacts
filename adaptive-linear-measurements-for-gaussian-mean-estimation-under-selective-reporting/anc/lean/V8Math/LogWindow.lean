import V8Math.LargeLog

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit
variable {n : ℕ} {L : ℝ}

theorem B_bounds (h : LargeLog n L) : L-2.01 ≤ B L ∧ B L ≤ L-2 := by
  have hp := h.pos
  have hr : (2*Real.log L-120)/L ≤ 0.01 := (div_le_iff₀ hp).mpr (by linarith [h.log_low])
  have hs : 0 ≤ (2*Real.log L-120)/L := div_nonneg (by linarith [h.log_high]) hp.le
  unfold B
  constructor <;> linarith

theorem B_pos (h : LargeLog n L) : 0 < B L := by linarith [h.big,(B_bounds h).1]

theorem delta_B (h : LargeLog n L) : delta L*B L = Real.log 3 := div_mul_cancel₀ _ (B_pos h).ne'

theorem delta_window (h : LargeLog n L) : 1/L ≤ delta L ∧ delta L ≤ 2/L := by
  rw [delta,div_le_div_iff₀ h.pos (B_pos h),div_le_div_iff₀ (B_pos h) h.pos]
  have hl := mul_le_mul_of_nonneg_right Real.log_three_gt_d9.le h.pos.le
  have hu := mul_le_mul_of_nonneg_right Real.log_three_lt_d9.le h.pos.le
  constructor <;> linarith [h.big,(B_bounds h).1,(B_bounds h).2]

theorem delta_small (h : LargeLog n L) : delta L ∈ Ioc (0:ℝ) 0.41 := by
  obtain ⟨hl,hu⟩ := delta_window h
  exact ⟨(one_div_pos.mpr h.pos).trans_le hl,hu.trans ((div_le_iff₀ h.pos).mpr (by linarith [h.big]))⟩

theorem start_window (h : LargeLog n L) :
    start L ∈ Icc (-1:ℝ) 1 ∧ start L-2/L ≥ -1 ∧ start L+2/L ≤ 1 ∧
    delta L ≤ 1-delta L-start L := by
  have hh : 0 < 1/L := one_div_pos.mpr h.pos
  have hu : 1/L ≤ 0.01 := (div_le_iff₀ h.pos).mpr (by linarith [h.big])
  unfold start
  have hd := (delta_window h).2
  rw [show (3:ℝ)/L = 3*(1/L) by ring,show (2:ℝ)/L = 2*(1/L) by ring]
  rw [show (2:ℝ)/L = 2*(1/L) by ring] at hd
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith

theorem z_window (h : LargeLog n L) :
    L-2.01 ≤ zStar L ∧ zStar L ≤ L-2 ∧ H (zStar L) ≤ B L-1/L := by
  have hp := h.pos
  have hr : (2*Real.log L-60)/L ≤ 0.01 := (div_le_iff₀ hp).mpr (by linarith [h.log_low])
  have hs : 0 ≤ (2*Real.log L-60)/L := div_nonneg (by linarith [h.log_high]) hp.le
  have hl : L-2.01 ≤ zStar L := by unfold zStar;linarith
  have hv : 0 < zStar L := by linarith [h.big]
  refine ⟨hl,by unfold zStar;linarith,(hazard_upper hv).trans ?_⟩
  have ht : 1/zStar L ≤ 2/L := (div_le_div_iff₀ hv hp).mpr (by linarith [h.big])
  rw [show B L = zStar L + 60/L by unfold B zStar;ring]
  have hh : 0 < 1/L := one_div_pos.mpr h.pos
  rw [show (60:ℝ)/L = 60*(1/L) by ring]
  rw [show (2:ℝ)/L = 2*(1/L) by ring] at ht
  linarith

theorem baseline_window (h : LargeLog n L) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 2/L) :
    Real.exp (d*(L/8+d/2)) ≤ 1.5 := by
  have hp := h.pos
  have ht : d ≤ 0.01 := hu.trans ((div_le_iff₀ hp).mpr (by linarith [h.big]))
  have hb : d*L ≤ 2 := (le_div_iff₀ hp).mp hu
  have ha : d*(L/8+d/2) ≤ 0.3 := by nlinarith
  refine (Real.exp_le_exp.mpr ha).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.3)
    (by norm_num)).trans (by norm_num)

theorem sign_window (h : LargeLog n L) :
    0 < hZero L ∧ hZero L ≤ 1/L ∧ Real.exp (hZero L*(tail L+hZero L/2)) ≤ √3 := by
  have hp := h.pos
  have hl : 0 < Real.log L := by linarith [h.log_high]
  have ha : 0 < a := by linarith [a_range.1]
  have hz : 0 < hZero L := by unfold hZero;positivity
  have hu : hZero L ≤ 1/L := by
    rw [hZero,div_le_div_iff₀ (by positivity) hp]
    linarith [mul_le_mul_of_nonneg_right a_range.2.le hp.le,
      show 0 ≤ 10*Real.log L/L by positivity]
  refine ⟨hz,hu,?_⟩
  rw [← exp_a,Real.exp_le_exp]
  have hh : tail L+hZero L/2 ≤ L+10*Real.log L/L := by
    have he := div_le_div_of_nonneg_right (show 1 ≤ 4*Real.log L by linarith [h.log_high]) hp.le
    unfold tail
    rw [show 10*Real.log L/L = 6*Real.log L/L + 4*Real.log L/L by ring]
    linarith
  exact (mul_le_mul_of_nonneg_left hh hz.le).trans_eq
    (div_mul_cancel₀ _ (by positivity : L+10*Real.log L/L ≠ 0))

end PrivateBit

end
end V8.RealModel
