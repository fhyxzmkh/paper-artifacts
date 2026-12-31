import V8Math.SmallScale

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem reciprocal_shift {L s c : ℝ} (hl : 100 ≤ L) (hs : |s| ≤ 3) (hc : |c| ≤ 1) :
    0 ≤ L^4*((c/(L-s))^2-c^2/L^2-2*s*c^2/L^3) ∧
    L^4*((c/(L-s))^2-c^2/L^2-2*s*c^2/L^3) ≤ 40 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hs
  have hp : 0 < L := by linarith
  have hd : 0 < L-s := by linarith
  have he : L^4*((c/(L-s))^2-c^2/L^2-2*s*c^2/L^3) =
      c^2*s^2*(L*(3*L-2*s)/(L-s)^2) := by field_simp;ring
  rw [he]
  have hm : 0 ≤ 3*L-2*s := by linarith
  have hh : L*(3*L-2*s)/(L-s)^2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb hp.le]
  have ht : c^2 ≤ 1 := by nlinarith [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have hu : s^2 ≤ 9 := by nlinarith
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul (mul_le_mul ht hu (sq_nonneg _) zero_le_one) hh
    (by positivity) (by norm_num)).trans (by norm_num)

namespace PrivateBit
variable {n : ℕ} {L : ℝ}

theorem a_sq : 0.29 ≤ a^2 ∧ a^2 ≤ 0.31 := by
  constructor <;> nlinarith [a_range.1,a_range.2]

theorem expansion_shift (h : LargeLog n L) {s : ℝ} (hs : |s| ≤ 3) :
    (a^2/L^2 + 2*s*a^2/L^3) ≤ (a/(L-s))^2 ∧
    (a/(L-s))^2 ≤ a^2/L^2 + 2*s*a^2/L^3+40/L^4 := by
  have hp := h.pos
  have ha := reciprocal_shift (by linarith [h.big] : 100 ≤ L) hs
    (show |a| ≤ 1 by rw [abs_le];constructor <;> linarith [a_range.1,a_range.2])
  have ht := (le_div_iff₀ (by positivity : 0 < L^4)).mpr ((mul_comm _ _).trans_le ha.2)
  have hh := nonneg_of_mul_nonneg_right ha.1 (by positivity)
  constructor <;> linarith only [ht,hh]

theorem target_shift (h : LargeLog n L) :
    leading L-240/L^4 ≤ (delta L/2)^2 := by
  let s := 2+(2*Real.log L-120)/L
  have hp := h.pos
  have he : L-s = B L := by unfold B s;ring
  have hs : |s| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [he,(B_bounds h).1,(B_bounds h).2]
  rw [show delta L/2 = a/(L-s) by rw [he,delta,a];ring]
  apply le_trans _ (expansion_shift h hs).1
  rw [show a^2/L^2+2*s*a^2/L^3 = leading L-240*a^2/L^4 by unfold s leading;field_simp;ring]
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right (by linarith [a_sq.2]) (by positivity))

theorem small_shift (h : LargeLog n L) :
    leading L ≤ hZero L^2 + 9/L^3*(1/2) - 8/L^6 := by
  have hp := h.pos
  let s := -(10*Real.log L/L)
  have hs : -0.01 ≤ s ∧ s ≤ 0 := by
    unfold s
    exact ⟨neg_le_neg ((div_le_iff₀ hp).mpr (by linarith [h.log_low])),
      neg_nonpos.mpr (div_nonneg (by linarith [h.log_high]) hp.le)⟩
  have he := (expansion_shift h (show |s| ≤ 3 by
    rw [abs_le];constructor <;> linarith [hs.1,hs.2])).1
  rw [show a/(L-s) = hZero L by unfold s hZero;ring] at he
  apply le_trans _ (sub_le_sub (add_le_add he le_rfl) le_rfl)
  have hb : 4*a^2*(Real.log L/L) ≤ 0.01 := by
    have hm := (div_le_iff₀ hp).mpr (show Real.log L ≤ 0.001*L by linarith [h.log_low])
    have hn := mul_le_mul_of_nonneg_left hm (sq_nonneg a)
    linarith [a_sq.2]
  have ht := mul_le_mul_of_nonneg_right hs.1 (sq_nonneg a)
  have hr : 8/L^3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (show (8:ℝ) ≤ 2^3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [h.big]) _)
  apply le_of_mul_le_mul_left _ (show 0 < L^3 by positivity)
  rw [leading,show L^3*(a^2/L^2+4*a^2/L^3+4*a^2*Real.log L/L^4) =
    L*a^2+4*a^2+4*a^2*(Real.log L/L) by field_simp,
    show L^3*(a^2/L^2+2*s*a^2/L^3+9/L^3*(1/2)-8/L^6) =
    L*a^2 + 2*s*a^2 + 9/2-8/L^3 by field_simp]
  linarith [a_sq.2]

end PrivateBit

end
end V8.RealModel
