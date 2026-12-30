import Paper.UpperOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

namespace Paper

theorem momentOrder_polynomialTolerance {n T : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    momentOrder n T ((n : ℝ)^(-a)) = min (T : ℝ) (1+a) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos hn₁
  have hδ : (n : ℝ)^(-a) ≠ 0 := (Real.rpow_pos_of_pos hn₀ _).ne'
  unfold momentOrder
  rw [ite_eq_right hδ, Real.log_div hn₀.ne' hδ, Real.log_rpow hn₀]
  congr 1
  field_simp
  ring

theorem rateTarget_polynomialTolerance {n T : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 0 ≤ a) (hT : 1+a ≤ T) :
    min 1 ((T : ℝ)/n) ≤ rateTarget n T ((n : ℝ)^(-a)) ∧
      rateTarget n T ((n : ℝ)^(-a)) ≤ (1+a) * min 1 ((T : ℝ)/n) := by
  have h := momentOrder_polynomialTolerance (T := T) hn a
  rw [min_eq_right hT] at h
  unfold rateTarget
  rw [h]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : (T : ℝ) ≤ (T : ℝ)*(1+a) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1+a by linarith) (Nat.cast_nonneg T)
  refine ⟨min_le_min le_rfl (div_le_div_of_nonneg_right hp hnR.le),?_⟩
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ 1+a), mul_one]
  refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans_eq ?_)
  ring

theorem clipping_upper_rate_log_factor {n T : ℕ} (hn : 2 ≤ n) (hln : 1 ≤ Real.log (n : ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (hJ : momentOrder n T δ < T) (hs : (T : ℝ)*Real.log (n/δ) ≤ n) :
    min 1 ((T : ℝ)*Real.log (n/δ)/n) =
      Real.log n * rateTarget n T δ := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos hn₁
  have harg : Real.log (n/δ)/Real.log n < T := by
    by_contra! h
    simp only [momentOrder, ite_eq_right hδ.ne', min_eq_left h, lt_self_iff_false] at hJ
  have h : momentOrder n T δ = Real.log (n/δ)/Real.log n := by
    simp only [momentOrder, ite_eq_right hδ.ne', min_eq_right harg.le]
  unfold rateTarget
  rw [h, min_eq_right ((div_le_one hn₀).2 hs)]
  have he : (T : ℝ) * (Real.log (n/δ)/Real.log n) / n =
      ((T : ℝ)*Real.log (n/δ)/n) / Real.log n := by ring
  have hu : (T : ℝ) * (Real.log (n/δ)/Real.log n) / n ≤ 1 := by
    rw [he]
    exact (div_le_one hl).mpr (((div_le_one hn₀).2 hs).trans hln)
  rw [min_eq_right hu, he]
  field_simp

end Paper
