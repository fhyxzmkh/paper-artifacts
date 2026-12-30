import Paper.ReplicatedSwap
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false

open Set

namespace Paper

private theorem continuous_ratio_log_branch {S : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 S)) (h₀ : f 0 = 0)
    (hR : ∀ s ∈ Icc 0 S, 0 < (Complex.exp (f s)).re)
    {s : ℝ} (hs : s ∈ Icc 0 S) : Complex.log (Complex.exp (f s)) = f s := by
  let g (u : ℝ) := (f u).im
  have hg : ContinuousOn g (Icc 0 s) :=
    Complex.continuous_im.comp_continuousOn
      (hf.mono (fun _ h => ⟨h.1, h.2.trans hs.2⟩))
  have hg₀ : g 0 = 0 := by simp [g, h₀]
  have hl : -Real.pi < g s := by
    by_contra! h
    have hm : -Real.pi ∈ Icc (g s) (g 0) := ⟨h, by rw [hg₀]; linarith [Real.pi_pos]⟩
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hs.1 hg hm
    have hz := hR u ⟨hu.1, hu.2.trans hs.2⟩
    rw [Complex.exp_re] at hz
    change 0 < Real.exp (f u).re * Real.cos (g u) at hz
    rw [he, Real.cos_neg, Real.cos_pi, mul_neg, mul_one] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Real.exp_nonneg _))) hz
  have hu : g s < Real.pi := by
    by_contra! h
    have hm : Real.pi ∈ Icc (g 0) (g s) := ⟨by rw [hg₀]; exact Real.pi_pos.le, h⟩
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hs.1 hg hm
    have hz := hR u ⟨hu.1, hu.2.trans hs.2⟩
    rw [Complex.exp_re] at hz
    change 0 < Real.exp (f u).re * Real.cos (g u) at hz
    rw [he, Real.cos_pi, mul_neg, mul_one] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Real.exp_nonneg _))) hz
  exact Complex.log_exp hl hu.le

/-- Along a continuous path starting at zero, a ratio in the half-radius disk
selects the principal logarithm and has a quantitative log bound. -/
theorem continuousLog_near_one {S : ℝ} {F : ℝ → ℂ} (hF : ContinuousOn F (Icc 0 S))
    (h₀ : F 0 = 0) (hBound : ∀ s ∈ Icc 0 S, ‖Complex.exp (F s) - 1‖ ≤ 1 / 2)
    (s : ℝ) (hs : s ∈ Icc 0 S) :
    Complex.log (Complex.exp (F s)) = F s ∧
      ‖F s‖ ≤ (3 / 2) * ‖Complex.exp (F s) - 1‖ := by
  have hR (u : ℝ) (hu : u ∈ Icc 0 S) : 0 < (Complex.exp (F u)).re := by
    have he := (Complex.abs_re_le_norm (Complex.exp (F u) - 1)).trans (hBound u hu)
    simp only [Complex.sub_re, Complex.one_re] at he
    have hh := (abs_le.mp he).1
    linarith
  have he := continuous_ratio_log_branch hF h₀ hR hs
  have h := Complex.norm_log_one_add_half_le_self (hBound s hs)
  rw [show 1 + (Complex.exp (F s) - 1) = Complex.exp (F s) by ring, he] at h
  exact ⟨he, h⟩

theorem finiteCharacteristic_re_lower {A : Type*} [Fintype A] (p z : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) (u : ℝ) :
    1 - (u ^ 2 / 2) * (∑ a, p a * (z a)^2) ≤
      (complexExpectation p (fun a => phase (u * z a))).re := by
  have he : (complexExpectation p (fun a => phase (u * z a))).re =
      ∑ a, p a * Real.cos (u * z a) := by
    simp only [complexExpectation, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, phase, Complex.exp_re, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      Real.exp_zero, one_mul]
  have hh : ∑ a, p a * (1 - (u * z a)^2 / 2) ≤ ∑ a, p a * Real.cos (u * z a) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos (hp a)
  have hpoly (a : A) : p a * (1 - (u * z a)^2 / 2) = p a - (u^2 / 2) * (p a * (z a)^2) := by ring
  simp only [hpoly, Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hh
  rw [← he] at hh
  exact hh

theorem finiteCharacteristic_modulus_lower {A : Type*} [Fintype A] (p z : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) (u : ℝ) :
    1 - (u ^ 2 / 2) * (∑ a, p a * (z a)^2) ≤
      ‖complexExpectation p (fun a => phase (u * z a))‖ :=
  (finiteCharacteristic_re_lower p z hp hm u).trans (Complex.re_le_norm _)

end Paper
