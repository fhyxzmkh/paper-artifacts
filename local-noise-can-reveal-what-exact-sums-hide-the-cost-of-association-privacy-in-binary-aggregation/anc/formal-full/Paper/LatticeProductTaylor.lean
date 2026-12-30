import Paper.LatticeCharacteristicTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

namespace Paper

private theorem norm_product_difference_le {α : Type*} (S : Finset α) (p q : α → ℂ)
    (hp : ∀ t ∈ S, ‖p t‖ ≤ 1) (hq : ∀ t ∈ S, ‖q t‖ ≤ 1) :
    ‖(∏ t ∈ S, p t) - ∏ t ∈ S, q t‖ ≤ ∑ t ∈ S, ‖p t - q t‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert t S ht ih =>
    rw [Finset.prod_insert ht, Finset.prod_insert ht, Finset.sum_insert ht]
    have hsub : S ⊆ insert t S := Finset.subset_insert _ _
    have hp' (i : α) (hi : i ∈ S) : ‖p i‖ ≤ 1 := hp i (hsub hi)
    have hq' (i : α) (hi : i ∈ S) : ‖q i‖ ≤ 1 := hq i (hsub hi)
    let P := ∏ i ∈ S, p i
    let Q := ∏ i ∈ S, q i
    have hP : ‖P‖ ≤ 1 := by
      unfold P
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hp').trans_eq (by simp)
    have hqt := hq t (Finset.mem_insert_self _ _)
    change ‖p t * P - q t * Q‖ ≤ _
    rw [show p t * P - q t * Q = (p t-q t)*P + q t*(P-Q) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h₁ : ‖p t-q t‖ * ‖P‖ ≤ ‖p t-q t‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    have h₂ : ‖q t‖ * ‖P-Q‖ ≤ ‖P-Q‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hqt (norm_nonneg _)
    exact add_le_add h₁ (h₂.trans (ih hp' hq'))

theorem biasedSign_product_centered_error {n : ℕ} (hn : 0 < n) {s u : ℝ} (m : Fin n → ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2) (hm : ∀ i, |m i| ≤ u)
    (hs : |s / Real.sqrt (n : ℝ)| ≤ 1/2) :
    ‖(∏ i, biasedSignCharacteristic (m i) (s/Real.sqrt n)) *
        Complex.exp (-(((s/Real.sqrt n)*(∑ i, m i) : ℝ) : ℂ)*Complex.I) -
        (Real.exp (-s^2/2) : ℂ)‖ ≤ |s|^4/n + |s|^3/Real.sqrt n + u^2*s^2 := by
  let x := s / Real.sqrt (n : ℝ)
  let C := Complex.exp (-((x*(∑ i, m i) : ℝ) : ℂ)*Complex.I)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hSqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have hExp (i : Fin n) : ‖Complex.exp (signGaussianExponent (m i) x)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)
  have hNorm (i : Fin n) : ‖biasedSignCharacteristic (m i) x‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [biasedSignCharacteristic_norm_sq]
    have h := (sq_le_sq₀ (abs_nonneg (m i)) (by norm_num : (0 : ℝ) ≤ 1)).mpr
      ((hm i).trans (hu'.trans (by norm_num)))
    simp only [sq_abs,one_pow] at h
    have hh := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (Real.sin x))
    linarith only [hh]
  have hcenter : ‖C‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hmatch :
      (∏ i, Complex.exp (signGaussianExponent (m i) x)) * C = (Real.exp (-s^2/2) : ℂ) := by
    dsimp only [C]
    rw [← Complex.exp_sum, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    apply Complex.ext
    · simp only [Complex.add_re, Complex.re_sum, signGaussianExponent, Complex.mul_re,
        Complex.neg_re, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        Complex.neg_im, mul_zero, neg_zero, zero_mul, sub_zero, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold x
      rw [div_pow, Real.sq_sqrt hn'.le]
      field_simp
    · simp [signGaussianExponent, Complex.mul_im]
      rw [← Complex.ofReal_pow, Complex.ofReal_im, neg_zero, zero_div]
      rw [show (∑ i, m i*x) = x*(∑ i, m i) by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
      ring
  have hdiff := norm_product_difference_le Finset.univ
    (fun i => biasedSignCharacteristic (m i) x) (fun i => Complex.exp (signGaussianExponent (m i) x))
    (fun i _ => hNorm i) (fun i _ => hExp i)
  change ‖(∏ i, biasedSignCharacteristic (m i) x) * C - _‖ ≤ _
  rw [← hmatch, ← sub_mul, norm_mul, hcenter, mul_one]
  refine hdiff.trans ((Finset.sum_le_sum (fun i _ =>
    biasedSignCharacteristic_taylor _ _ ((hm i).trans hu') hs)).trans ?_)
  have hsum : ∑ i : Fin n, (|x|^4 + |x|^3 + (m i)^2*x^2) ≤
      (n : ℝ) * (|x|^4 + |x|^3 + u^2*x^2) := by
    rw [show (n : ℝ) * (|x|^4 + |x|^3 + u^2*x^2) =
        ∑ _ : Fin n, (|x|^4 + |x|^3 + u^2*x^2) by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]]
    apply Finset.sum_le_sum
    intro i _
    have h := (sq_le_sq₀ (abs_nonneg _) hu).mpr (hm i)
    rw [sq_abs] at h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  refine hsum.trans_eq ?_
  have hS2 := Real.sq_sqrt hn'.le
  have hS3 : (Real.sqrt (n : ℝ))^3 = (n : ℝ)*Real.sqrt n := by rw [pow_succ, hS2]
  have hS4 : (Real.sqrt (n : ℝ))^4 = (n : ℝ)^2 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hS2]
  dsimp only [x]
  rw [abs_div, abs_of_pos hSqrtPos, div_pow, div_pow, div_pow, hS2, hS3, hS4]
  field_simp

end Paper
