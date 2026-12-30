import Paper.ConsequenceScales

set_option autoImplicit false

namespace Paper

noncomputable def frontierTolerance (n : ℕ) (b : ℝ) : ℝ :=
  Real.exp (-((n : ℝ)^b * Real.log n))

theorem momentOrder_frontierTolerance {n T : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    momentOrder n T (frontierTolerance n b) = min (T : ℝ) (1+(n : ℝ)^b) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hl := Real.log_pos hn₁
  have hδ : 0 < frontierTolerance n b := Real.exp_pos _
  unfold momentOrder
  rw [ite_eq_right hδ.ne', Real.log_div hn₀.ne' hδ.ne', frontierTolerance, Real.log_exp]
  congr 1
  field_simp
  ring

private theorem min_one_real_rpow {x q : ℝ} (hx : 1 ≤ x) :
    min 1 (x^q) = x^(min 0 q) := by
  by_cases hq : 0 ≤ q
  · rw [min_eq_left hq, Real.rpow_zero, min_eq_left]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx hq
  · rw [min_eq_right (le_of_not_ge hq), min_eq_right]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx (le_of_not_ge hq)

theorem frontierTolerance_rateTarget_bounds_of_comparison {n T : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hb : 0 ≤ b) {C : ℝ} (hC : 2 ≤ C)
    (hTlo : (n : ℝ)^a / C ≤ T) (hThi : (T : ℝ) ≤ C*(n : ℝ)^a) :
    (n : ℝ)^min 0 (a+min a b-1) / C^2 ≤ rateTarget n T (frontierTolerance n b) ∧
      rateTarget n T (frontierTolerance n b) ≤ C^2*(n : ℝ)^min 0 (a+min a b-1) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hNb : (1 : ℝ) ≤ (n : ℝ)^b := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hn₁ hb
  have hP : (n : ℝ)^(min a b) = min ((n : ℝ)^a) ((n : ℝ)^b) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow_of_exponent_le hn₁ h)]
    · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow_of_exponent_le hn₁ h)]
  let J := momentOrder n T (frontierTolerance n b)
  have hJlo : (n : ℝ)^(min a b) / C ≤ J := by
    dsimp [J]
    rw [momentOrder_frontierTolerance hn, hP, ← min_div_div_right (show (0 : ℝ) ≤ C by linarith)]
    have hd : (n : ℝ)^b/C ≤ (n : ℝ)^b :=
      div_le_self (by positivity) (by linarith)
    exact le_min ((min_le_left _ _).trans hTlo) ((min_le_right _ _).trans (by linarith))
  have hJhi : J ≤ C*(n : ℝ)^(min a b) := by
    dsimp [J]
    rw [momentOrder_frontierTolerance hn, hP, mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ C)]
    exact le_min ((min_le_left _ _).trans hThi) ((min_le_right _ _).trans (by nlinarith))
  have hJ₀ : 0 ≤ J := (by positivity : 0 ≤ (n : ℝ)^(min a b)/C).trans hJlo
  have he : (n : ℝ)^a * (n : ℝ)^(min a b) / n = (n : ℝ)^(a+min a b-1) := by
    rw [Real.rpow_sub hn₀, Real.rpow_one, Real.rpow_add hn₀]
  have hlo : (n : ℝ)^(a+min a b-1)/C^2 ≤ (T : ℝ)*J/n := by
    rw [← he]
    have hh := mul_le_mul hTlo hJlo (by positivity) (Nat.cast_nonneg T)
    exact (show ((n : ℝ)^a * (n : ℝ)^(min a b) / n) / C^2 =
        (((n : ℝ)^a/C) * ((n : ℝ)^(min a b)/C)) / n by ring).le.trans
      (div_le_div_of_nonneg_right hh hn₀.le)
  have hhi : (T : ℝ)*J/n ≤ C^2*(n : ℝ)^(a+min a b-1) := by
    rw [← he]
    have hh := mul_le_mul hThi hJhi hJ₀ (by positivity)
    exact (div_le_div_of_nonneg_right hh hn₀.le).trans_eq (by ring)
  rw [← min_one_real_rpow hn₁]
  change (min 1 ((n : ℝ)^(a+min a b-1))) / C^2 ≤ min 1 ((T : ℝ)*J/n) ∧
    min 1 ((T : ℝ)*J/n) ≤ C^2 * min 1 ((n : ℝ)^(a+min a b-1))
  constructor
  · refine le_min ?_ ((div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg C)).trans hlo)
    exact (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg C)).trans ((div_le_one (by positivity)).mpr (by nlinarith))
  · rw [mul_min_of_nonneg _ _ (sq_nonneg C), mul_one]
    exact le_min ((min_le_left _ _).trans (by nlinarith)) ((min_le_right _ _).trans hhi)


theorem frontierTolerance_rateTarget_bounds {n T : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hb : 0 ≤ b)
    (hTlo : (n : ℝ)^a / 2 ≤ T) (hThi : (T : ℝ) ≤ 2*(n : ℝ)^a) :
    (n : ℝ)^min 0 (a+min a b-1) / 4 ≤ rateTarget n T (frontierTolerance n b) ∧
      rateTarget n T (frontierTolerance n b) ≤ 4*(n : ℝ)^min 0 (a+min a b-1) := by
  simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
    frontierTolerance_rateTarget_bounds_of_comparison hn hb (C := 2) le_rfl hTlo hThi

end Paper
