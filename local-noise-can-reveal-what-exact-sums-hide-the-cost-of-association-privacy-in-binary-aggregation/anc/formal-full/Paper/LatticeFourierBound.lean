import Paper.Testing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false

namespace Paper

noncomputable def biasedSignCharacteristic (m s : ℝ) : ℂ :=
  ⟨Real.cos s, m * Real.sin s⟩

theorem biasedSignCharacteristic_norm_sq (m s : ℝ) :
    ‖biasedSignCharacteristic m s‖^2 = 1 - (1 - m^2) * Real.sin s^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change Real.cos s * Real.cos s + (m * Real.sin s) * (m * Real.sin s) = _
  nlinarith only [Real.sin_sq_add_cos_sq s]

theorem biasedSignCharacteristic_norm_le_exp (m s : ℝ) :
    ‖biasedSignCharacteristic m s‖ ≤ Real.exp (-(1-m^2)*Real.sin s^2/2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [biasedSignCharacteristic_norm_sq, ← Real.exp_natCast_mul]
  rw [show ((2 : ℕ) : ℝ) * (-(1-m^2)*Real.sin s^2/2) =
      -(1-m^2)*Real.sin s^2 by push_cast; ring]
  linarith only [Real.add_one_le_exp (-(1-m^2)*Real.sin s^2)]

theorem two_div_pi_mul_abs_le_abs_sin {s : ℝ} (hs : |s| ≤ Real.pi / 2) :
    2 / Real.pi * |s| ≤ |Real.sin s| := by
  by_cases hp : 0 ≤ s
  · rw [abs_of_nonneg hp] at hs ⊢
    exact (Real.mul_le_sin hp hs).trans (le_abs_self _)
  · rw [abs_of_nonpos (le_of_not_ge hp)] at hs ⊢
    have h := Real.mul_le_sin (show 0 ≤ -s by linarith) hs
    rw [Real.sin_neg] at h
    exact h.trans (neg_le_abs _)

/-- On one fundamental lattice interval, the possible nonidentical bias of
each sign gives a common integrable Gaussian envelope. -/
theorem biasedSign_product_fourier_dominance {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    (hm : ∀ i, |m i| ≤ 1/2) {s : ℝ} (hs : |s| ≤ Real.pi * Real.sqrt n / 2) :
    ‖∏ i, biasedSignCharacteristic (m i) (s / Real.sqrt n)‖ ≤
      Real.exp (-s^2 / Real.pi^2) := by
  let z := s / Real.sqrt n
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn₀
  have hzl : |z| ≤ Real.pi / 2 := by
    rw [show z = s / Real.sqrt n from rfl, abs_div, abs_of_pos hsq]
    exact (div_le_iff₀ hsq).mpr (by linarith)
  have hz := two_div_pi_mul_abs_le_abs_sin hzl
  have hπ := Real.pi_pos
  have hzsq := (sq_le_sq₀ (by positivity : 0 ≤ 2/Real.pi*|z|) (abs_nonneg _)).mpr hz
  rw [mul_pow, sq_abs, sq_abs, div_pow] at hzsq
  have hfac (i : Fin n) :
      ‖biasedSignCharacteristic (m i) z‖ ≤ Real.exp (-z^2 / Real.pi^2) := by
    have hm' := (sq_le_sq₀ (abs_nonneg (m i)) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr (hm i)
    rw [sq_abs] at hm'
    have hsine := mul_le_mul_of_nonneg_right (show (1 : ℝ)/2 ≤ 1 - (m i)^2 by linarith) (sq_nonneg (Real.sin z))
    have hd : (4 : ℝ) / Real.pi^2 * z^2 ≤ Real.sin z^2 := by norm_num at hzsq ⊢; exact hzsq
    exact (biasedSignCharacteristic_norm_le_exp (m i) z).trans
      (Real.exp_le_exp.mpr (calc
        _ ≤ -((1 : ℝ)/2 * Real.sin z^2)/2 := by linarith only [hsine]
        _ ≤ -(4/Real.pi^2*z^2)/4 := by linarith only [hd]
        _ = _ := by ring))
  change ‖∏ i, biasedSignCharacteristic (m i) z‖ ≤ _
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hfac i)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
  congr 1
  unfold z
  rw [div_pow, Real.sq_sqrt hn₀.le]
  field_simp

end Paper
