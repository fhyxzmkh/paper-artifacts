import V8Math.BridgeParam

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem kMax_gap : b.kMax - b.k 1 = b.h*b.oddD 1 1 / b.B 2 := by
  unfold kMax k
  ring

theorem kp_top : b.kp 1 = b.kMax := by simp [kp,kMax]

theorem kp_bounds {a : ℝ} (ha : |a| ≤ 1) : b.kMin ≤ b.kp a ∧ b.kp a ≤ b.kMax := by
  have he : a*b.oddD 1 a = |a| *b.oddD 1 |a| := by
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      simp only [oddD,neg_neg]
      ring
  have hp := (b.B_pos 2).le
  unfold kMin kp kMax
  rw [he,show 2*b.h*b.D 0 0 = b.h*(2*b.D 0 0) by ring]
  constructor
  · apply div_le_div_of_nonneg_right _ hp
    exact mul_le_mul_of_nonneg_left ((b.evenD_low _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (abs_nonneg _) (b.oddD_ge _ (abs_nonneg _))))) b.hp.le
  · apply div_le_div_of_nonneg_right _ hp
    apply mul_le_mul_of_nonneg_left _ b.hp.le
    exact add_le_add (b.evenD_high _ ha) ((mul_le_of_le_one_left
      (b.oddD_ge _ (abs_nonneg _)) ha).trans (b.oddD_mono _ ha))

theorem kp_gap {a : ℝ} (ha : |a| ≤ 1) : |b.kp a - b.k 1| ≤ b.kMax-b.k 1 := by
  have h : b.k 1-b.kMin ≤ b.kMax-b.k 1 := by
    rw [b.kMax_gap,k,kMin,← sub_div,one_mul]
    apply div_le_div_of_nonneg_right _ (b.B_pos 2).le
    linarith only [mul_le_mul_of_nonneg_left (b.evenD_gap 0) b.hp.le]
  have g := b.kp_bounds ha
  rw [abs_le]
  constructor <;> linarith

end TailBridge

end
end V8.RealModel
