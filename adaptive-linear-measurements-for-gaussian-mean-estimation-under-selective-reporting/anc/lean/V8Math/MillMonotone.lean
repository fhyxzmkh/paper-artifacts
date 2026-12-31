import V8Math.MillSlope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N M p k : ℕ} {d : ℝ}

theorem millW_anti (h : MillRange M p d) (hm : M ≤ N) :
    millW N d ≤ millW M d := by
  have hh : (M:ℝ) ≤ N := by exact_mod_cast hm
  have ht := h.shift.1
  unfold millW centerW
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (add_le_add hh le_rfl)) ht.le)

theorem millC_anti (h : MillRange M p d) (hm : M ≤ N) :
    millC N p d ≤ millC M p d := by
  have hh : (M:ℝ) ≤ N := by exact_mod_cast hm
  have ht := h.F_range.1
  have hx : (0:ℝ) < M := by linarith [h.size]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) hx hh) (by positivity))

theorem millBracket_mono (h : MillRange M p d) (hm : M ≤ N) :
    millBracket M p d ≤ millBracket N p d := by
  have hn : MillRange N p d := ⟨h.reports.trans hm,h.rows,h.width⟩
  have hw := millW_anti h hm
  have ha := pow_le_pow_left₀ hn.W_range.1 hw 2
  have he : millAlpha N p d ≤ millAlpha M p d := add_le_add ha le_rfl
  have hc := mul_le_mul hw (millC_anti h hm) hn.C_range.1 h.W_range.1
  unfold millBracket millK
  linarith only [hc,mul_le_mul_of_nonneg_right he (mill_small_y h.D).1]

theorem mill_gap_mono (hk : k ≤ 100) (h : MillRange M p d) (hm : M ≤ N) :
    millFloor M p d-millCeiling M k ≤ millFloor N p d-millCeiling N k := by
  have hx := millS_anti hk h.reports hm
  have ht := mul_le_mul_of_nonneg_left (millBracket_mono h hm) (sq_nonneg (millJ d))
  have hs := div_le_div_of_nonneg_right (pow_le_pow_left₀
    (show 0 ≤ 0.02*millS N k by unfold millS;positivity)
    (mul_le_mul_of_nonneg_left hx (by norm_num)) 2) (by norm_num : (0:ℝ) ≤ 0.12)
  unfold millFloor millCeiling
  linarith only [millS_gap hk h hm,ht,hs]

end
end V8.RealModel
