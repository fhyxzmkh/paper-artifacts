import V8Math.TreeBudgetCutoff
import V8Math.OrderZone

open Real Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace Ranks

private theorem phi_eighth_bound {t : ℝ} (ht : 0 < t) : phi t ≤ 384/t^8 := by
  have he := Real.pow_div_factorial_le_exp (t^2/2) (by positivity) 4
  have he' : t^8/384 ≤ exp (t^2/2) := by
    norm_num [Nat.factorial,div_pow,← pow_mul,div_div] at he
    exact he
  have hexp : exp (-(t^2/2)) ≤ 384/t^8 := by
    rw [exp_neg,← one_div]
    calc
      _ ≤ 1/(t^8/384) := one_div_le_one_div_of_le (by positivity) he'
      _ = _ := by field_simp
  rw [phi_eq,show -t^2/2 = -(t^2/2) by ring]
  change stdPeak * exp (-(t^2/2)) ≤ _
  exact (mul_le_of_le_one_left (exp_pos _).le (by linarith only [peak_interval.2])).trans hexp

variable {n : ℕ} {ε t : ℝ}

/-- The site equation gives an absolute sample bound even if the band shrinks. -/
theorem Zone.sample_radius_scale (z : Zone n ε t) :
    t^11 ≤ 768*n*radius ε^2 := by
  have hc : normalizer ε ≤ 1 := (base_unit z.sel).2
  have ht := z.tp
  have hA := z.ap
  have hn := z.np
  have hphi := phi_eighth_bound ht
  have h := calc
    2*n*radius ε^2*normalizer ε*phi t ≤ 2*n*radius ε^2*phi t :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hc) (phi_pos _).le
    _ ≤ (2*n*radius ε^2)*(384/t^8) := mul_le_mul_of_nonneg_left hphi (by positivity)
  calc
    t^11 = t^3*t^8 := by ring
    _ = (2*n*radius ε^2*normalizer ε*phi t)*t^8 := by rw [z.equation]
    _ ≤ ((2*n*radius ε^2)*(384/t^8))*t^8 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp; ring

theorem Zone.sample_fourth_le (z : Zone n ε t) : t^4 ≤ (n:ℝ) := by
  have ht := z.tp
  have hA : radius ε ≤ 1 := by linarith [z.au]
  have hA2 : radius ε^2 ≤ 1 :=
    (pow_le_pow_left₀ z.ap.le hA 2).trans_eq (by norm_num)
  have hlarge : (768:ℝ) ≤ t^7 := (by norm_num : (768:ℝ) ≤ 128^7).trans
    (pow_le_pow_left₀ (by norm_num) z.big 7)
  apply le_of_mul_le_mul_right _ (pow_pos ht 7)
  calc
    t^4*t^7 = t^11 := by ring
    _ ≤ 768*n*radius ε^2 := z.sample_radius_scale
    _ ≤ 768*n := mul_le_of_le_one_right (by positivity) hA2
    _ ≤ n*t^7 := by simpa only [mul_comm (768:ℝ) (n:ℝ)] using
      mul_le_mul_of_nonneg_left hlarge z.np.le

theorem Zone.treeQueryLimit_uniform (z : Zone n ε t) (l : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    (treeQueryLimit n (treeInitialPower l t D):ℝ) ≤ 28*D*n/roundWeight l t := by
  have ht : 1 ≤ t := by linarith [z.big]
  let b : ℕ := 2^treeInitialPower l t D
  have hb : (b:ℝ) ≤ t^2 := by
    simpa only [b,Nat.cast_pow,Nat.cast_ofNat] using treeInitialPower_size_le l ht hD
  have hN : b*b ≤ n := by
    have hb2 : (b:ℝ)^2 ≤ t^4 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg b) hb 2).trans_eq (by ring)
    exact_mod_cast (show (b:ℝ)*(b:ℝ) ≤ (n:ℝ) from by
      rw [← pow_two]
      exact hb2.trans z.sample_fourth_le)
  exact treeQueryLimit_scaled l ht (zero_lt_one.trans_le hD) hN

theorem Zone.tree_overflow_remainder (z : Zone n ε t) {b : ℕ} (hb : (b:ℝ) ≤ t^2) :
    (b:ℝ)^3/n ≤ 768*radius ε^2/t^5 := by
  have hpow : (b:ℝ)^3 ≤ t^6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg b) hb 3).trans_eq (by ring)
  calc
    _ ≤ t^6/n := div_le_div_of_nonneg_right hpow z.np.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ z.np (pow_pos z.tp 5)]
      calc
        _ = t^11 := by ring
        _ ≤ _ := z.sample_radius_scale.trans_eq (by ring)

end Ranks
end
end V8.RealModel
