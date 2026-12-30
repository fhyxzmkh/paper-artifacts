import Paper.ConsistencyRisks

set_option autoImplicit false

namespace Paper

theorem polynomialTolerance_risk_rates {ε γ B a : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B) (ha : 0 ≤ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T →
        let δ := (n : ℝ)^(-a)
        let r := min 1 ((T : ℝ)/n)
        let r₀ := min 1 ((T : ℝ)^2/n)
        c*r ≤ optimalCoordinateRisk n T ε δ ∧ optimalCoordinateRisk n T ε δ ≤ C*r ∧
        c*r ≤ optimalRegularJointRisk n T ε δ γ B ∧ optimalRegularJointRisk n T ε δ γ B ≤ C*r ∧
        c*r₀ ≤ optimalCoordinateRisk n T ε 0 ∧ optimalCoordinateRisk n T ε 0 ≤ C*r₀ ∧
        c*r₀ ≤ optimalRegularJointRisk n T ε 0 γ B ∧ optimalRegularJointRisk n T ε 0 γ B ≤ C*r₀ := by
  obtain ⟨c,C,hc,hC,N,hN,h⟩ := arbitraryTolerance_rate ε γ B hε hγ hγ₁ hB
  let N' := max N ⌈1+a⌉₊
  have ha₁ : 1 ≤ 1+a := by linarith
  refine ⟨c,C*(1+a),hc,by positivity,N',hN.trans (le_max_left _ _),?_⟩
  intro n T hn hT
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hTN : N ≤ T := (le_max_left _ _).trans hT
  have hTc : 1+a ≤ (T : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right N ⌈1+a⌉₊).trans hT))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hδ₀ : 0 ≤ (n : ℝ)^(-a) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hδ₁ : (n : ℝ)^(-a) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn₁ (neg_nonpos.mpr ha)
  obtain ⟨hjl,hju,hcl,hcu,_⟩ := h n T hnN hTN _ hδ₀ hδ₁
  obtain ⟨hjl₀,hju₀,hcl₀,hcu₀,_⟩ := h n T hnN hTN 0 le_rfl zero_le_one
  have hP := rateTarget_polynomialTolerance (hN.trans hnN) (T := T) ha hTc
  have hl := mul_le_mul_of_nonneg_left hP.1 hc.le
  have hu := mul_le_mul_of_nonneg_left hP.2 hC.le
  rw [← mul_assoc] at hu
  have hExact : rateTarget n T 0 = min 1 ((T : ℝ)^2/n) := by
    simp only [rateTarget,momentOrder,ite_true,pow_two]
  rw [hExact] at hjl₀ hju₀ hcl₀ hcu₀
  have he : C * min 1 ((T : ℝ)^2/n) ≤ (C*(1+a))*min 1 ((T : ℝ)^2/n) := by
    apply mul_le_mul_of_nonneg_right _ (le_min (by norm_num) (by positivity))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha₁ hC.le
  exact ⟨hl.trans hcl,hcu.trans hu,hl.trans hjl,hju.trans hu,hcl₀,hcu₀.trans he,hjl₀,hju₀.trans he⟩

end Paper
