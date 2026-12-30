import Paper.FrontierScales
import Paper.ArbitraryTolerance

set_option autoImplicit false

namespace Paper

theorem frontierExponent_one_third (b : ℝ) :
    min 0 ((1:ℝ)/3+min (1/3) b-1) = -(2/3-min (1/3) b) := by
  have h : min (1/3 : ℝ) b ≤ 1/3 := min_le_left _ _
  rw [min_eq_right (show (1:ℝ)/3+min (1/3) b-1 ≤ 0 by linarith)]
  ring

theorem frontierExponent_two_thirds (b : ℝ) :
    min 0 ((2:ℝ)/3+min (2/3) b-1) = -max 0 (1/3-b) := by
  by_cases h : b ≤ (1:ℝ)/3
  · rw [min_eq_right (show b ≤ (2:ℝ)/3 by linarith),
      min_eq_right (show (2:ℝ)/3+b-1 ≤ 0 by linarith),
      max_eq_right (show 0 ≤ (1:ℝ)/3-b by linarith)]
    ring
  · have hb : (1:ℝ)/3 ≤ b := le_of_not_ge h
    have hm : (1:ℝ)/3 ≤ min (2/3) b := le_min (by norm_num) hb
    rw [min_eq_left (show (0:ℝ) ≤ 2/3+min (2/3) b-1 by linarith),
      max_eq_left (show (1:ℝ)/3-b ≤ 0 by linarith),neg_zero]

theorem frontierTolerance_risk_rates {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B)
    (a b C : ℝ) (hb : 0 ≤ b) (hC : 2 ≤ C) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T → (n : ℝ)^a/C ≤ T → (T : ℝ) ≤ C*(n : ℝ)^a →
        let δ := frontierTolerance n b
        let P := (n : ℝ)^min 0 (a+min a b-1)
        l*P ≤ optimalCoordinateRisk n T ε δ ∧ optimalCoordinateRisk n T ε δ ≤ u*P ∧
        l*P ≤ optimalRegularJointRisk n T ε δ γ B ∧ optimalRegularJointRisk n T ε δ γ B ≤ u*P := by
  obtain ⟨l,u,hl,hu,N,hN,h⟩ := arbitraryTolerance_rate ε γ B hε hγ hγ₁ hB
  have hC₀ : 0 < C := by linarith
  refine ⟨l/C^2,u*C^2,by positivity,by positivity,N,hN,?_⟩
  intro n T hn hT ht₁ ht₂
  have hδ₀ : 0 < frontierTolerance n b := Real.exp_pos _
  have hδ₁ : frontierTolerance n b ≤ 1 := by
    unfold frontierTolerance
    apply Real.exp_le_one_iff.2
    have hN₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog := Real.log_nonneg hN₁
    exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog)
  have hx := frontierTolerance_rateTarget_bounds_of_comparison (hN.trans hn) hb hC ht₁ ht₂
  obtain ⟨hjl,hju,hcl,hcu,_⟩ := h n T hn hT _ hδ₀.le hδ₁
  have hLow := mul_le_mul_of_nonneg_left hx.1 hl.le
  have hUp := mul_le_mul_of_nonneg_left hx.2 hu.le
  rw [← mul_assoc] at hUp
  have hl' : l/C^2 * (n : ℝ)^min 0 (a+min a b-1) ≤ l*rateTarget n T (frontierTolerance n b) := by
    calc
      _ = l * ((n : ℝ)^min 0 (a+min a b-1)/C^2) := by ring
      _ ≤ _ := hLow
  exact ⟨hl'.trans hcl,hcu.trans hUp,hl'.trans hjl,hju.trans hUp⟩

end Paper
