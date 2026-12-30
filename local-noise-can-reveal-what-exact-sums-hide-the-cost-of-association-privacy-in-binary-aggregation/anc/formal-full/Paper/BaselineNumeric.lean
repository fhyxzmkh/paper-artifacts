import Paper.BaselineApprox

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T n : ℕ}

theorem baseline_clip_log_bounds (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ ∧ δ ≤ 1) :
    1 ≤ Real.log (4*(n : ℝ)/δ) ∧
      Real.log ((n : ℝ)/δ) ≤ Real.log (4*(n : ℝ)/δ) ∧
      Real.log (4*(n : ℝ)/δ) ≤ 3*Real.log ((n : ℝ)/δ) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hndiv : (2 : ℝ) ≤ (n : ℝ)/δ :=
    (le_div_iff₀ hδ.1).2 (by linarith [hδ.2])
  have hndiv₀ : 0 < (n : ℝ)/δ := by linarith
  have hL := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hndiv
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [mul_div_assoc, Real.log_mul (by norm_num) hndiv₀.ne', h4]
  exact ⟨by linarith [log_two_ge_half], by linarith [log_two_ge_half], by linarith⟩

theorem baseline_clip_exp (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-3 * Real.log (4*(n : ℝ)/δ)) = (δ/(4*(n : ℝ)))^3 := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : 0 < (4*(n : ℝ)/δ) := by positivity
  rw [neg_mul, Real.exp_neg]
  change (Real.exp ((3 : ℕ) * Real.log (4 * (n : ℝ) / δ)))⁻¹ = _
  rw [Real.exp_natCast_mul, Real.exp_log h, ← inv_pow, inv_div]

theorem baseline_clip_error_small (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ ∧ δ ≤ 1) :
    let η := 2*Real.exp (-3 * Real.log (4*(n : ℝ)/δ))
    2*((n : ℝ)*η) ≤ δ ∧ 4*η ≤ 1/(n : ℝ)^2 := by
  dsimp only
  rw [baseline_clip_exp hn hδ.1]
  let x := δ/(4*(n : ℝ))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hx₀ : 0 ≤ x := div_nonneg hδ.1.le (by positivity)
  have hx₁ : x ≤ 1/(4*(n : ℝ)) :=
    div_le_div_of_nonneg_right hδ.2 (by positivity)
  have hx₂ : x ≤ 1 := hx₁.trans ((div_le_one (by positivity)).2 (by linarith))
  have hx₃ : x^3 ≤ x^2 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx₂)]
  have hx₄ : x^2 ≤ x := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₂)]
  constructor
  · calc
      _ ≤ 2 * ((n : ℝ) * (2 * x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hx₃.trans hx₄) (by norm_num)) hn₀.le) (by norm_num)
      _ = _ := by unfold x; field_simp; ring
  · calc
      _ ≤ 4 * (2 * (1/(4*(n : ℝ)))^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hx₃.trans (pow_le_pow_left₀ hx₀ hx₁ _)) (by norm_num)) (by norm_num)
      _ = 1/(2*(n : ℝ)^2) := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])

theorem baseline_clip_mu_lower {ε ℓ : ℝ} (hn : 0 < n) (hε : 0 < ε) (hT : 0 < T) (hℓ : 1 ≤ ℓ)
    (hsize : (T : ℝ)*ℓ ≤ n) (hc : 1/(n : ℝ) ≤ baselineConstant ε) :
    1/(n : ℝ)^2 ≤ baselineGain ε T ℓ := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hc₀ := baselineConstant_pos hε
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  have hD : 0 < Real.sqrt ((T : ℝ)*ℓ) := Real.sqrt_pos.mpr (by positivity)
  have hD₂ : Real.sqrt ((T : ℝ)*ℓ) ≤ n := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hn₀.le, hsize.trans (by nlinarith [mul_nonneg hn₀.le (sub_nonneg.mpr hn₁)])⟩
  unfold baselineGain
  calc
    _ = (1/(n : ℝ))/n := by field_simp
    _ ≤ baselineConstant ε / n := div_le_div_of_nonneg_right hc hn₀.le
    _ ≤ _ := div_le_div_of_nonneg_left hc₀.le hD hD₂

theorem baseline_gain_risk_scale {ε ℓ : ℝ} (hn : 0 < n) (hε : 0 < ε) (hT : 0 < T) (hℓ : 1 ≤ ℓ) :
    1/((n : ℝ)*baselineGain ε T ℓ^2) = ((T : ℝ)*ℓ)/((n : ℝ)*baselineConstant ε^2) := by
  have hc := baselineConstant_pos hε
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  rw [baselineGain_sq hT hℓ]
  have h : 0 < (T : ℝ)*ℓ := by positivity
  field_simp

end Paper

