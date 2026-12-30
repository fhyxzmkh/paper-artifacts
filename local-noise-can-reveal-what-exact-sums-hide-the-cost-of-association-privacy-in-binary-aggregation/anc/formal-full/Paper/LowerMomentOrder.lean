import Paper.UpperOrder

set_option autoImplicit false

namespace Paper

noncomputable def lowerMomentOrder (n T : ℕ) (δ : ℝ) : ℕ :=
  2 * ⌊momentOrder n T δ / 128⌋₊

theorem lowerMomentOrder_bounds {n T : ℕ} (hn : 2 ≤ n) (hT : 0 < T)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hJ : 256 ≤ momentOrder n T δ) :
    Even (lowerMomentOrder n T δ) ∧ 4 ≤ lowerMomentOrder n T δ ∧
      momentOrder n T δ / 128 ≤ (lowerMomentOrder n T δ : ℝ) ∧
      64 * (lowerMomentOrder n T δ : ℝ) ≤ momentOrder n T δ ∧
      2 * lowerMomentOrder n T δ ≤ T := by
  let J := momentOrder n T δ
  let r := ⌊J / 128⌋₊
  have hJ₂ : 2 ≤ J / 128 := by dsimp [J]; linarith
  have hl : (r : ℝ) ≤ J / 128 := Nat.floor_le (by linarith)
  have hu : J / 128 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : 2 ≤ r := (Nat.le_floor_iff (by linarith : 0 ≤ J / 128)).2 (by simpa using hJ₂)
  have hT' := (momentOrder_bounds hn hT hδ₀ hδ₁).2
  change Even (2*r) ∧ 4 ≤ 2*r ∧ _ ∧ _ ∧ 2*(2*r) ≤ T
  refine ⟨⟨r, by omega⟩, by omega, ?_, ?_, ?_⟩
  · change J / 128 ≤ ((2*r : ℕ) : ℝ)
    push_cast
    linarith
  · change 64 * ((2*r : ℕ) : ℝ) ≤ J
    push_cast
    linarith
  · exact_mod_cast (show ((2 * (2*r) : ℕ) : ℝ) ≤ T by push_cast; dsimp [J] at hl; linarith)

theorem tolerance_le_momentOrder_power {n T : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ≤ (n : ℝ) ^ (1 - momentOrder n T δ) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  rcases hδ.eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos hn₁
  have hJ : momentOrder n T δ ≤ Real.log ((n : ℝ)/δ) / Real.log n := by
    rw [momentOrder, ite_eq_right hp.ne']
    exact min_le_right _ _
  have hJl := (le_div_iff₀ hl).1 hJ
  rw [Real.log_div hn₀.ne' hp.ne'] at hJl
  rw [Real.le_rpow_iff_log_le hp hn₀]
  linarith

/-- The choice h = 2 floor(J/128) makes the paper's cumulative error bounded
by 2/n. This bound is uniform over dimensions, tolerances, and channels. -/
theorem lowerMomentOrder_error_bound {n T : ℕ} (hn : 2 ≤ n) (hnT : T ≤ n) (hT : 0 < T)
    {δ d C : ℝ} (hd : 0 ≤ d) (hδ : d ≤ δ) (hδ₁ : δ ≤ 1)
    (hJ : 256 ≤ momentOrder n T δ) (hC : 0 ≤ C) (hCn : C ≤ n) :
    let h := lowerMomentOrder n T δ
    C^h * (h : ℝ)^(10*h : ℕ) *
      ((n : ℝ)^((h : ℝ)/2-1)*d+(n : ℝ)^(-(31 : ℝ)*(h : ℝ))) ≤ 2 / (n : ℝ) := by
  have hδ₀ := hd.trans hδ
  obtain ⟨_, h4, _, h64, h2⟩ := lowerMomentOrder_bounds hn hT hδ₀ hδ₁ hJ
  let h := lowerMomentOrder n T δ
  let J := momentOrder n T δ
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hh : h ≤ n := by dsimp [h]; omega
  have hhR : (h : ℝ) ≤ n := by exact_mod_cast hh
  have hh₀ : (4 : ℝ) ≤ h := by exact_mod_cast h4
  have hcp : C^h * (h : ℝ)^(10*h : ℕ) ≤ (n : ℝ)^(11*(h : ℝ)) := by
    rw [show (11*(h : ℝ)) = ((h + 10*h : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hC hCn _) (pow_le_pow_left₀ (by positivity) hhR _)
      (by positivity) (by positivity)
  have hnon : 0 ≤ (n : ℝ)^((h : ℝ)/2-1)*d+(n : ℝ)^(-(31 : ℝ)*(h : ℝ)) := by positivity
  change C^h * (h : ℝ)^(10*h : ℕ) * _ ≤ _
  refine (mul_le_mul_of_nonneg_right hcp hnon).trans ?_
  have hD : d ≤ (n : ℝ)^(1-J) := hδ.trans (tolerance_le_momentOrder_power hn hδ₀)
  have hfirst :
      (n : ℝ)^(11*(h : ℝ)) * ((n : ℝ)^((h : ℝ)/2-1)*d) ≤ (n : ℝ)^(-1 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity)).trans ?_
    rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    change 64 * (h : ℝ) ≤ J at h64
    linarith
  have hsecond : (n : ℝ)^(11*(h : ℝ)) * (n : ℝ)^(-(31 : ℝ)*(h : ℝ)) ≤
      (n : ℝ)^(-1 : ℝ) := by
    rw [← Real.rpow_add hn₀]
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    linarith
  rw [mul_add]
  exact (add_le_add hfirst hsecond).trans_eq (by rw [Real.rpow_neg_one]; ring)

end Paper
