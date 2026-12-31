import V8Math.LinearWindow

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def batchCut (z : ℝ) := z-3*log z/z
def riskSeries (ε z : ℝ) := radius ε^2*(1/z^2+6*log z/z^4)

theorem batchCut_sq {z : ℝ} (hz : 0 < z) :
    batchCut z^2 = z^2-6*log z+(3*log z/z)^2 := by
  unfold batchCut
  field_simp
  ring

namespace LinearWindow

variable {N m l : ℕ} {ε x z : ℝ} (h : LinearWindow N m l ε x z)
include h

theorem zb : 256 ≤ z := h.big.trans h.z_lower

theorem zlog : 0 ≤ log z := log_nonneg (by linarith [h.zb])

theorem B_floor : z-3 ≤ batchCut z := by
  have hu : 3*log z/z ≤ 3 := (div_le_iff₀ h.zp).mpr (by linarith [log_le_sub_one_of_pos h.zp])
  unfold batchCut
  linarith

theorem B_half : z/2 ≤ batchCut z := by linarith [h.B_floor,h.zb]

theorem B_big : 128 ≤ batchCut z := by linarith [h.B_half,h.zb]

theorem Bp : 0 < batchCut z := by linarith [h.B_big]

theorem B_upper : batchCut z ≤ x := by
  have h1 : 9*log z ≤ 2*z^2 := by nlinarith [h.zb,log_le_sub_one_of_pos h.zp]
  have hh : (3*log z/z)^2 ≤ 2*log z := by
    rw [div_pow,div_le_iff₀ (pow_pos h.zp _)]
    linarith [mul_le_mul_of_nonneg_left h1 h.zlog]
  apply le_of_sq_le_sq _ h.xp.le
  rw [batchCut_sq h.zp]
  linarith [h.z_sq,log_le_log h.xp h.z_lower]

theorem B_effective : effective N m l (batchCut z) ≤ effective N m l x :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left (roundWeight_mono l
    (by linarith [h.B_big]) h.B_upper) (by positivity))

def hard := Edge.mk ε (batchCut z) h.sel h.B_big

end LinearWindow

end
end V8.RealModel
