import V8Math.SignSeries

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {m N : ℕ} {ε s : ℝ}

theorem signVariance_lower : 0.36338 ≤ signVariance := by
  rw [signVariance]
  linarith [biasUnit_bounds.2.1]

theorem sign_entropy_upper (he : |ε| ≤ 1/2) :
    2*signEntropy ε ≤ ε^2*(signVariance+ε^2) := by
  have hd : 9 ≤ 12*(1-ε^2) := by nlinarith [sq_abs ε,abs_nonneg ε]
  have h := (sign_entropy_error he).2.trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd)
  linarith [show 0 ≤ ε^4 by positivity]

theorem gain_fixed_lower (he : ε ∈ Ioc (0:ℝ) (1/2)) (hs : 0 ≤ s) (m N : ℕ) :
    1-(s*(m*ε^2)+ε^2)*(signVariance+ε^2) ≤
      fixedMinimax N ⌈s*m⌉₊ ε / (capBiasUnit*ε)^2 := by
  have hp := he.1
  have hn := biasUnit_pos
  have hc : (⌈s*m⌉₊:ℝ) ≤ s*m+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have ht := (abs_of_pos he.1).le.trans he.2
  have ha := mul_le_mul hc (sign_entropy_upper ht) (by linarith [(sign_KL ht).2]) (by positivity)
  rw [le_div_iff₀ (by positivity),mul_comm capBiasUnit]
  apply le_trans _ (sign_fixed he N _)
  rw [mul_comm ((ε*capBiasUnit)^2)]
  exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (sq_nonneg _)

theorem gain_fixed_bounded (he : ε ∈ Ioc (0:ℝ) (1/2)) (hh : 1 ≤ N*ε^2)
    (hm : 1 ≤ m) :
    fixedMinimax N m ε / (capBiasUnit*ε)^2 ≤ 4 := by
  have he' := he.1
  have hb := biasUnit_pos
  have hn : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro hz
    rw [hz,Nat.cast_zero,zero_mul] at hh
    linarith)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hl : (1+ε)/N ≤ 1.5*ε^2 := by rw [div_le_iff₀ hn'];linarith [he.2]
  have ht := average_subset hn hm (show 0 < 1 by omega)
    (show ε ∈ Ioc (0:ℝ) 1 from ⟨he.1,by linarith [he.2]⟩)
  rw [div_le_iff₀ (by positivity),← batch_fixed]
  apply ((batch_le_subset _ _ _ _).trans ht).trans
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_right biasUnit_bounds.1 (sq_nonneg ε),sq_nonneg ε]

end
end V8.RealModel
