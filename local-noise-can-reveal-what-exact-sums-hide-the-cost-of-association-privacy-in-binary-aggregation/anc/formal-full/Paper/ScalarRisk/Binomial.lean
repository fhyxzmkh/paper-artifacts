import Paper.ScalarRisk.Count
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false

namespace Paper.ScalarRisk

open Polynomial
open scoped BigOperators

private def bitIndicator (b : Bool) : ℕ := if b then 1 else 0

private theorem bitCount_eq_indicator_sum {n : ℕ} (x : Bits n) :
    (bitCount x).val = ∑ i, bitIndicator (x i) := by
  have h (i : Fin n) : bitIndicator (x i) = if x i = true then 1 else 0 := by
    cases x i <;> rfl
  simp only [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

private noncomputable def bernPGF (p : ℝ) : ℝ[X] := C (1 - p) + C p * X

private theorem bitResponsePGF (g : ℝ) (b : Bool) :
    (∑ y, C (transition g b y) * X ^ bitIndicator y) =
      if b = true then bernPGF ((1 + g) / 2) else bernPGF ((1 - g) / 2) := by
  have h₁ : 1 - (1 + g) / 2 = (1 - g) / 2 := by ring
  have h₂ : 1 - (1 - g) / 2 = (1 + g) / 2 := by ring
  simp only [bernPGF, h₁, h₂]
  cases b <;> simp [transition, bitIndicator, add_comm]

private theorem bitWeightPGF {n : ℕ} (g : ℝ) (x : Bits n) :
    (∑ y : Bits n, C (bitWeight g x y) * X ^ (bitCount y).val) =
      bernPGF ((1 + g) / 2) ^ (bitCount x).val *
        bernPGF ((1 - g) / 2) ^ (n - (bitCount x).val) := by
  calc
    _ = ∑ y : Bits n, ∏ i, C (transition g (x i) (y i)) * X ^ bitIndicator (y i) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← bitCount_eq_indicator_sum,
        bitWeight, map_prod]
    _ = ∏ i, ∑ b, C (transition g (x i) b) * X ^ bitIndicator b :=
      (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
        C (transition g (x i) b) * X ^ bitIndicator b)).symm
    _ = _ := by
      simp only [bitResponsePGF]
      rw [Finset.prod_ite (fun _ => bernPGF ((1 + g) / 2))
        (fun _ => bernPGF ((1 - g) / 2)), Finset.prod_const, Finset.prod_const]
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i = true)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      have hc : (Finset.univ.filter fun i : Fin n => ¬ x i = true).card = n - (bitCount x).val := by
        change (Finset.univ.filter fun i : Fin n => ¬ x i = true).card =
          n - (Finset.univ.filter fun i : Fin n => x i = true).card
        omega
      rw [hc]
      rfl

/-- Mass at k for a binomial count with m trials and success probability p. -/
noncomputable def binomialCountMass (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)

private theorem bernPGF_pow_coeff (p : ℝ) (m k : ℕ) :
    ((bernPGF p)^m).coeff k = binomialCountMass m p k := by
  have h : (bernPGF p)^m =
      ∑ j ∈ Finset.range (m + 1), C (binomialCountMass m p j) * X^j := by
    rw [bernPGF, add_comm (C (1 - p)), add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [binomialCountMass, mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · have hk : m < k := by omega
    simp [binomialCountMass, Nat.choose_eq_zero_of_lt hk]

/-- This is the convolution of Bin(r,(1+g)/2) and Bin(n-r,(1-g)/2). -/
theorem scalarMass_eq_binomial_convolution {n : ℕ} (g : ℝ) (r k : Fin (n + 1)) :
    scalarMass n g r k = ∑ ij ∈ Finset.antidiagonal k.val,
      binomialCountMass r.val ((1 + g) / 2) ij.1 *
        binomialCountMass (n - r.val) ((1 - g) / 2) ij.2 := by
  let x := representative r
  have hh : (∑ y : Bits n, C (bitWeight g x y) * X ^ (bitCount y).val).coeff k.val =
      countMass g x k := by
    rw [finsetSum_coeff]
    unfold countMass
    apply Finset.sum_congr rfl
    intro y _
    rw [coeff_C_mul_X_pow]
    by_cases hy : bitCount y = k
    · simp [hy]
    · have hv : (bitCount y).val ≠ k.val := fun hh => hy (Fin.ext hh)
      simp [hy, Ne.symm hv]
  change countMass g x k = _
  rw [← hh, bitWeightPGF]
  simp only [x, bitCount_representative, coeff_mul, bernPGF_pow_coeff]

end Paper.ScalarRisk
