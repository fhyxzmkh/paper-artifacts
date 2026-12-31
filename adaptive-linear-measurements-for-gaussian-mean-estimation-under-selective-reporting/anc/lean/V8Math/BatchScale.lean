import V8Math.BatchCut
import V8Math.EdgeLocation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace LinearWindow

variable {N m l : ℕ} {ε x z : ℝ} (h : LinearWindow N m l ε x z)
include h

theorem B_gauss : effective N m l x * ε^2 * phi (batchCut z) ≤ z^3 := by
  have he : phi (batchCut z) = stdPeak*exp (-(batchCut z)^2/2) := phi_eq _
  have hh : stdPeak ≤ 1 := by linarith [peak_interval.2]
  rw [h.target,he,mul_left_comm,← exp_add]
  apply (mul_le_of_le_one_left (exp_pos _).le hh).trans
  have hm : exp (3*log z) = z^3 := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,exp_log h.zp]
  rw [← hm,exp_le_exp,batchCut_sq h.zp]
  linarith [sq_nonneg (3*log z/z)]

theorem B_entropy : h.hard.η N m l ≤ 2^70 / h.hard.B^2 := by
  have hb := h.Bp
  have h₁ := mul_le_mul_of_nonneg_right h.B_effective (sq_nonneg ε)
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (phi_pos (batchCut z)).le).trans h.B_gauss
  have h₃ := pow_le_pow_left₀ h.nz (show z ≤ 2*batchCut z by linarith [h.B_half]) 3
  change 2^67*effective N m l (batchCut z)*ε^2*phi (batchCut z)/batchCut z^5 ≤
    2^70/batchCut z^2
  field_simp
  linarith

theorem B_inverse : 1/z^2+6*log z/z^4 ≤ 1/batchCut z^2 := by
  have hb := h.Bp
  have hz := h.zp
  have ht : 2*(3*log z) ≤ z^2 := by nlinarith [log_le_sub_one_of_pos hz,h.zb]
  have he : batchCut z*z = z^2-3*log z := by
    rw [batchCut,sub_mul,div_mul_cancel₀ _ hz.ne',sq]
  have hl := mul_le_mul_of_nonneg_left (show 0 ≤ 3*z^2-2*(3*log z) by linarith [sq_nonneg z])
    (sq_nonneg (3*log z))
  have hi : (z^2+6*log z)*(batchCut z*z)^2 ≤ z^6 := by
    rw [he]
    linarith only [hl]
  field_simp
  apply le_of_mul_le_mul_right _ (pow_pos hz 2)
  linarith only [hi]

theorem series_le : riskSeries ε z ≤ h.hard.a^2/h.hard.B^2 := by
  have hh := mul_le_mul_of_nonneg_left h.B_inverse (sq_nonneg (radius ε))
  rw [← mul_div_assoc,mul_one] at hh
  exact hh

end LinearWindow

end
end V8.RealModel
