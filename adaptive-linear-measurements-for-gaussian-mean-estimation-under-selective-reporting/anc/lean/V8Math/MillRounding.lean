import V8Math.MillCast

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace MillCheck
variable {N k p : ℕ}

theorem W_bound (N : ℕ) (hk : k ≤ 100) : millW N (millWidth k)^2 ≤ (W2 N k : ℝ) := by
  have hj : 0 < millJ (millWidth k) := by linarith [(millJ_range (mill_width_pos hk)).1]
  have hl := unit_limits.1
  rw [MillRange.W_sq,W2]
  push_cast
  rw [J_cast]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right unit_limits.2.1 (sq_nonneg _)) (by positivity))

theorem C_bound (h : MillRange N p (millWidth k)) (hk : k ≤ 100) :
    millC N p (millWidth k)^2 ≤ (C2 N k p : ℝ) := by
  have hf := h.F_range.1
  have hu := pow_le_pow_left₀ (sq_nonneg _) unit_limits.2.2 2
  rw [← pow_mul] at hu
  unfold C2 millC
  push_cast
  rw [Real.sq_sqrt (by positivity)]
  have hx := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (F_bound hk) (Nat.cast_nonneg p)) (Nat.cast_nonneg N)
  exact mul_le_mul hx (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num)))
    (by positivity) (le_trans (by positivity) hx)

theorem alpha_bound (N p : ℕ) (hk : k ≤ 100) :
    millAlpha N p (millWidth k) ≤ (alpha N k p : ℝ) := by
  unfold alpha millAlpha millK
  push_cast
  rw [mul_assoc (2:ℝ) ((p:ℝ)+1)]
  exact add_le_add (W_bound N hk) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Y_lower hk) (by positivity)) (by norm_num))

def cross (N p : ℕ) (d : ℝ) := millJ d^2*(2*millW N d*millC N p d)

theorem penalty_bound (h : MillRange N p (millWidth k)) (hk : k ≤ 100) :
    cross N p (millWidth k)^2 ≤ (penalty N k p : ℝ) := by
  have hw := W_bound N hk
  have hc := C_bound h hk
  have hp := mul_le_mul hw hc (sq_nonneg _) ((sq_nonneg _).trans hw)
  unfold penalty cross
  push_cast
  rw [J_cast]
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ millJ (millWidth k)^4 by positivity)]

theorem base_bound (h : MillRange N p (millWidth k)) (hk : k ≤ 100) (hp : 1 ≤ p) :
    (base N k p : ℝ) ≤ millFloor N p (millWidth k)+cross N p (millWidth k) := by
  let d := millWidth k
  have hu : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (p-1:ℝ)+2*millAlpha N p d ≤ (p-1:ℝ)+2*(alpha N k p:ℝ) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (alpha_bound N p hk) (by norm_num))
  have h₂ := mul_le_mul h₁ (Y_lower hk) (mill_small_y h.D).1 (le_trans
    (add_nonneg (sub_nonneg.mpr hu) (mul_nonneg (by norm_num) h.alpha_range.1)) h₁)
  have h₃ : (1-(hi:ℝ)-(B k:ℝ))/((hi:ℝ)*(N+100)) ≤
      (1-millUnit^2-millB d)/(millUnit^2*(N+100)) := by
    have h₄ := (B_bounds hk).2
    have h₅ : 1-(hi:ℝ)-(B k:ℝ) ≤ 1-millUnit^2-millB d :=
      sub_le_sub (sub_le_sub le_rfl unit_limits.2.2) (B_bounds hk).1
    have h₆ := millUnit_pos
    exact div_le_div₀ (h₄.le.trans h₅) h₅ (by positivity)
      (mul_le_mul_of_nonneg_right unit_limits.2.2 (by positivity))
  unfold base millFloor millBracket millK cross
  push_cast
  rw [J_cast]
  unfold d at *
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (millJ (millWidth k)))]

end MillCheck

end
end V8.RealModel
