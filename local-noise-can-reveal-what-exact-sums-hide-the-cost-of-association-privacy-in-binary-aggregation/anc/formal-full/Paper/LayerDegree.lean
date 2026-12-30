import Paper.LayerMoments
import Paper.InterpolationRepair
import Mathlib.RingTheory.Polynomial.Pochhammer

set_option autoImplicit false

open Polynomial

namespace Paper

noncomputable def choosePolynomial (j : ℕ) : ℝ[X] :=
  C ((j.factorial : ℝ)⁻¹) * descPochhammer ℝ j

@[simp] theorem choosePolynomial_eval_nat (k j : ℕ) :
    (choosePolynomial j).eval (k : ℝ) = k.choose j := by
  rw [choosePolynomial, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc]
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [inv_mul_cancel₀ hf, one_mul]

theorem choosePolynomial_natDegree_le (j : ℕ) : (choosePolynomial j).natDegree ≤ j := by
  unfold choosePolynomial
  exact (Polynomial.natDegree_mul_le).trans (by simp [descPochhammer_natDegree])

private theorem layerPolynomial_expand {T k : ℕ} (hk : k ≤ T) :
    layerPolynomial T k = ∑ i ∈ Finset.range (k + 1),
      C ((-2 : ℝ) ^ i * (k.choose i : ℝ)) * X ^ i * (1 + X) ^ (T - i) := by
  have he : (1 - X : ℝ[X]) = C (-2 : ℝ) * X + (1 + X) := by
    simp only [map_neg, map_ofNat]
    ring
  rw [layerPolynomial, he, add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  have hpow : (1 + X : ℝ[X]) ^ (k - i) * (1 + X) ^ (T - k) = (1 + X) ^ (T - i) := by
    rw [← pow_add, show k - i + (T - k) = T - i by omega]
  calc
    _ = C ((-2 : ℝ) ^ i * (k.choose i : ℝ)) * X ^ i *
        ((1 + X) ^ (k - i) * (1 + X) ^ (T - k)) := by
      simp only [mul_pow, map_mul, map_pow, map_natCast]
      ring
    _ = _ := by rw [hpow]

theorem layerPolynomial_coeff_expanded {T k : ℕ} (hk : k ≤ T) (j : ℕ) :
    (layerPolynomial T k).coeff j =
      ∑ i ∈ Finset.range (j + 1), (-2 : ℝ) ^ i * (k.choose i : ℝ) * ((T - i).choose (j - i) : ℝ) := by
  let f (i : ℕ) : ℝ := (-2 : ℝ) ^ i * (k.choose i : ℝ) * ((T - i).choose (j - i) : ℝ)
  rw [layerPolynomial_expand hk]
  simp only [finsetSum_coeff, mul_assoc (C _) (X ^ _) _, coeff_C_mul, coeff_X_pow_mul',
    coeff_one_add_X_pow, mul_ite, mul_zero]
  change (∑ i ∈ Finset.range (k + 1), if i ≤ j then f i else 0) = ∑ i ∈ Finset.range (j + 1), f i
  rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2)
  · intro i hi hnot
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hki : k < i := by
      by_contra! hik
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hik), hij⟩)
    simp [f, Nat.choose_eq_zero_of_lt hki]

/-- The order-j coefficient of the layer polynomial as a polynomial in the layer index. -/
noncomputable def layerMomentPolynomial (T j : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (j + 1),
    C ((-2 : ℝ) ^ i * ((T - i).choose (j - i) : ℝ)) * choosePolynomial i

theorem layerMomentPolynomial_eval {T k : ℕ} (hk : k ≤ T) (j : ℕ) :
    (layerMomentPolynomial T j).eval (k : ℝ) = (layerPolynomial T k).coeff j := by
  rw [layerPolynomial_coeff_expanded hk]
  unfold layerMomentPolynomial
  change evalRingHom (k : ℝ) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change eval (k : ℝ) (C _ * choosePolynomial i) = _
  simp only [eval_mul, eval_C, choosePolynomial_eval_nat]
  ring

theorem layerMomentPolynomial_natDegree_le (T j : ℕ) :
    (layerMomentPolynomial T j).natDegree ≤ j := by
  unfold layerMomentPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  calc
    _ ≤ (choosePolynomial i).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ i := choosePolynomial_natDegree_le i
    _ ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)

end Paper