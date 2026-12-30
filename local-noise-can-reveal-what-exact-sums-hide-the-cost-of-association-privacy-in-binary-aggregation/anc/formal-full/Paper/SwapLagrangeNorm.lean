import Paper.SwapInterpolation

set_option autoImplicit false

namespace Paper

open scoped BigOperators Polynomial
open Polynomial

private theorem sum_norm_coeff_mul_linear_le (p : ℂ[X]) (c : ℂ) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), ‖(p*(X-C c)).coeff k‖) ≤
      (∑ k ∈ Finset.range (m+1), ‖p.coeff k‖)*(1+‖c‖) := by
  have hshift : (∑ k ∈ Finset.range (m+1), ‖(p*X).coeff k‖) =
      ∑ k ∈ Finset.range m, ‖p.coeff k‖ := by
    rw [Finset.sum_range_succ']
    simp only [coeff_mul_X, coeff_mul_X_zero, norm_zero, add_zero]
  have hpoint (k : ℕ) : ‖(p*(X-C c)).coeff k‖ ≤ ‖(p*X).coeff k‖ + ‖p.coeff k*c‖ := by
    rw [mul_sub, coeff_sub, coeff_mul_C]
    exact norm_sub_le _ _
  calc
    (∑ k ∈ Finset.range (m+1), ‖(p*(X-C c)).coeff k‖) ≤
        ∑ k ∈ Finset.range (m+1), (‖(p*X).coeff k‖ + ‖p.coeff k*c‖) :=
      Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (∑ k ∈ Finset.range m, ‖p.coeff k‖) +
        (∑ k ∈ Finset.range (m+1), ‖p.coeff k‖)*‖c‖ := by
      rw [Finset.sum_add_distrib, hshift]
      simp only [norm_mul, Finset.sum_mul]
    _ ≤ _ := by
      rw [mul_add,mul_one]
      exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ _)) (fun _ _ _ => norm_nonneg _)) _

theorem sum_norm_coeff_prod_linear_le {α : Type*} [DecidableEq α] (A : Finset α)
    (x : α → ℂ) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), ‖(∏ a ∈ A, (X-C (x a))).coeff k‖) ≤
      ∏ a ∈ A, (1+‖x a‖) := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    rw [Finset.sum_range_succ']
    simp
  | insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_comm (X-C (x a)), mul_comm (1+‖x a‖)]
    exact (sum_norm_coeff_mul_linear_le _ _ _).trans (mul_le_mul_of_nonneg_right ih (by positivity))

/-- The exact coefficient ℓ1 bound for the equally spaced Lagrange basis in Appendix B.2. -/
theorem equallySpaced_lagrange_sum_norm_coeff_le {s : ℝ} (hs : 0 < s) {L i : ℕ}
    (hL : 0 < L) (hi : i ≤ L) :
    let b := Lagrange.basis (Finset.range (L+1)) (equallySpacedNode s L) i
    let B := (1+s)^L*((L : ℝ)/s)^L/((i.factorial : ℝ)*((L-i).factorial : ℝ))
    (∑ k ∈ Finset.range (L+1), ‖b.coeff k‖) ≤ B ∧ B ≤ (2*Real.exp 1*(1+s)/s)^L := by
  let x := equallySpacedNode s L
  let A := (Finset.range (L+1)).erase i
  let b := Lagrange.basis (Finset.range (L+1)) x i
  let B := (1+s)^L*((L : ℝ)/s)^L/((i.factorial : ℝ)*((L-i).factorial : ℝ))
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast hL
  have hm : i ∈ Finset.range (L+1) := Finset.mem_range.mpr (by omega)
  have hcard : A.card = L := by simp [A, Finset.card_erase_of_mem hm]
  have hB : ∏ j ∈ A, (1+‖x j‖) ≤ (1+s)^L := by
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro j hj
    have hj' := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    obtain ⟨h₀,h₁⟩ := equallySpacedNode_real_mem hs hL (show j ≤ L by omega)
    unfold x equallySpacedNode
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact add_le_add_right h₁ _
  have hb : b = C (∏ j ∈ A, (x i-x j)⁻¹) * ∏ j ∈ A, (X-C (x j)) := by
    unfold b
    rw [Lagrange.basis, show (Finset.range (L+1)).erase i = A from rfl]
    simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have hdist (j : ℕ) : ‖x i-x j‖ = s/(L : ℝ) * |(i : ℝ)-(j : ℝ)| := by
    unfold x equallySpacedNode
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg hs.le hL₀.le)]
  have hden : ‖∏ j ∈ A, (x i-x j)⁻¹‖ =
      (((s/(L : ℝ))^L) * ((i.factorial : ℝ)*((L-i).factorial : ℝ)))⁻¹ := by
    simp only [norm_prod, norm_inv, Finset.prod_inv_distrib, hdist, Finset.prod_mul_distrib,
      Finset.prod_const, hcard]
    rw [show ∏ j ∈ A, |(i : ℝ)-(j : ℝ)| = _ from grid_abs_sub_product L i hi]
  have hfi : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hfj : ((L-i).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (L-i)
  have hfL : (L.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
  have hchoose : (L.choose i : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast Nat.choose_le_two_pow L i
  have hfac : (L.choose i : ℝ)*(i.factorial : ℝ)*((L-i).factorial : ℝ) = (L.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  change (∑ k ∈ Finset.range (L+1), ‖b.coeff k‖) ≤ B ∧ B ≤ _
  constructor
  · rw [hb]
    simp only [coeff_C_mul, norm_mul, ← Finset.mul_sum, hden]
    refine (mul_le_mul_of_nonneg_left ((sum_norm_coeff_prod_linear_le A x L).trans hB)
      (by positivity)).trans_eq ?_
    unfold B
    rw [mul_inv_rev, ← inv_pow, inv_div]
    ring
  · have he : Real.exp L = (Real.exp 1)^L := by rw [← Real.exp_natCast_mul, mul_one]
    calc
      B = ((1+s)/s)^L * ((L : ℝ)^L/(L.factorial : ℝ)) * (L.choose i : ℝ) := by
        unfold B
        rw [div_pow, div_pow]
        have hc : (L.choose i : ℝ) = (L.factorial : ℝ)/((i.factorial : ℝ)*((L-i).factorial : ℝ)) :=
          (eq_div_iff (mul_ne_zero hfi hfj)).2 (by simpa only [mul_assoc] using hfac)
        rw [hc]
        field_simp
      _ ≤ ((1+s)/s)^L*Real.exp L*2^L := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (L : ℝ) hL₀.le L)
          (by positivity)) hchoose (by positivity) (by positivity)
      _ = _ := by rw [he, mul_div_assoc, mul_assoc, mul_pow, mul_pow]; ring

end Paper

