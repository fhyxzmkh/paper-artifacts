import V8Math.MillFloor

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace MillRange
variable {N p : ℕ} {d : ℝ} (h : MillRange N p d)
include h

theorem C_range : millC N p d ∈ Icc (0:ℝ) 0.001 := by
  have hn : (0:ℝ) < N := by linarith [h.size]
  have hf := mul_le_mul h.budget h.F_range.2 h.F_range.1 (by norm_num)
  have hg : p*millF d/N ≤ 0.000025 := by
    rw [div_le_iff₀ hn]
    linarith only [hf,h.size]
  have hu : millUnit^4 ≤ 0.000092^2 := by
    rw [show 4 = 2*2 by rfl,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith [millUnit_sq.2]) 2
  have ht : p*(1.025*0.012)^2+100*millUnit^4 ≤ 0.031 := by
    linarith only [hu,h.budget]
  exact ⟨sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨by norm_num,
    (mul_le_mul hg ht (by positivity) (by norm_num)).trans (by norm_num)⟩⟩

theorem W_range : millW N d ∈ Icc (0:ℝ) 0.11 := by
  refine ⟨centerW_nonneg N h.shift.1 _,le_of_sq_le_sq ?_ (by norm_num)⟩
  have hj := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.9999) (millJ_range h.D).1 2
  have hm := mul_le_mul millUnit_sq.1 hj (by norm_num) (sq_nonneg _)
  have hh := mul_le_mul hm (show (1000100:ℝ) ≤ N+100 by linarith only [h.size])
    (by norm_num) (by positivity)
  rw [W_sq,div_le_iff₀ (by linarith only [hh])]
  linarith only [hh]

theorem W_upper : centerW N (0.012*millBeta d) 0.1 ≤ millW N d := by
  have ha := h.shift.1
  unfold millW centerW
  exact one_div_le_one_div_of_le (mul_pos ha (by positivity))
    (mul_le_mul_of_nonneg_right h.shift.2.1 (sqrt_nonneg _))

theorem alpha_range : millAlpha N p d ∈ Icc (0:ℝ) 0.04 := by
  have hb := pow_le_pow_left₀ h.W_range.1 h.W_range.2 2
  unfold millAlpha
  exact ⟨by linarith only [sq_nonneg (millW N d),h.K_range.1],
    by linarith only [hb,h.K_range.2]⟩

theorem cost : millUnit^2+millK p d+millB d < 1/2 := by
  linarith only [millUnit_sq.2,h.K_range.2,h.B_range.2]

theorem bracket : 0.98 ≤ millBracket N p d := by
  have hx : ((p:ℝ)-1)*millY 0.012 d ≤ millK p d := by
    unfold millK
    exact mul_le_mul_of_nonneg_right (by linarith) (mill_small_y h.D).1
  have ha : 0 ≤ 1-millAlpha N p d := by linarith only [h.alpha_range.2]
  have hb := mul_le_mul_of_nonneg_left hx ha
  have hc := mul_le_mul h.W_range.2 h.C_range.2 h.C_range.1 (by norm_num)
  unfold millBracket
  linarith only [hb,hc,h.K_range.2]

end MillRange

end
end V8.RealModel
