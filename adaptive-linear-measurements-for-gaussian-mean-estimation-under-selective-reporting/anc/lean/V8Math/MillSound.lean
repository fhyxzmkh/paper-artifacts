import V8Math.MillRounding
import V8Math.MillLoops

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace MillCheck
variable {N k p : ℕ} {L : ℚ}

theorem cert_sound (h : MillRange N p (millWidth k)) (hk : k ≤ 100) (hp : 1 ≤ p)
    (hc : cert N k p L = true) :
    (L:ℝ) < millFloor N p (millWidth k) := by
  rw [cert,decide_eq_true_eq] at hc
  have hh : (0:ℝ) < (base N k p:ℝ)-L := by exact_mod_cast hc.1
  have h₂ : (penalty N k p:ℝ) < ((base N k p:ℝ)-L)^2 := by exact_mod_cast hc.2
  have h₃ := (penalty_bound h hk).trans_lt h₂
  have h₄ : cross N p (millWidth k) < (base N k p:ℝ)-L := by
    by_contra! he
    exact h₃.not_ge (pow_le_pow_left₀ hh.le he 2)
  linarith only [h₄,base_bound h hk hp]

theorem S_bound (hN : 1000000 ≤ N) (hk : k ≤ 100) :
    millS N k ≤ (S N k : ℝ) := by
  have hm : 0 < N-3*k := by omega
  have hl := unit_limits.1
  unfold S millS
  push_cast
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left unit_limits.2.1 (by positivity))

theorem upper_bound (hN : 1000000 ≤ N) (hk : k ≤ 100) :
    millCeiling N k ≤ (upper N k : ℝ) := by
  have hs := S_bound hN hk
  have hh := pow_le_pow_left₀ (show 0 ≤ 0.02*millS N k by unfold millS;positivity)
    (mul_le_mul_of_nonneg_left hs (by norm_num)) 2
  unfold upper millCeiling q millBudget
  push_cast
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl hs) le_rfl)
    (div_le_div_of_nonneg_right hh (by norm_num))) le_rfl

theorem gap_sound (h : MillRange N p (millWidth k)) (hk : k ≤ 100) (hp : 1 ≤ p)
    (hc : cert N k p (upper N k+L) = true) :
    millCeiling N k+(L:ℝ) < millFloor N p (millWidth k) := by
  have hf := cert_sound h hk hp hc
  rw [Rat.cast_add] at hf
  exact lt_of_le_of_lt (add_le_add (upper_bound h.reports hk) le_rfl) hf

end MillCheck

end
end V8.RealModel
