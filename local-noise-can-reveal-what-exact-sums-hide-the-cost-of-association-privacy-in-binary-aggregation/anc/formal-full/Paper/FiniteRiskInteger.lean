import Paper.FiniteRiskRational

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

/-- Binomial weight with common denominator removed. -/
private def integralBinomial (n a b k : ℕ) : ℕ :=
  (if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0) *
    a ^ k * b ^ (n - k)

private theorem integralBinomial_def (n a b k : ℕ) :
    integralBinomial n a b k = n.choose k * a ^ k * b ^ (n - k) := by
  unfold integralBinomial
  split
  · rw [Nat.choose_eq_factorial_div_factorial ‹k ≤ n›]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ‹¬k ≤ n›)]

/-- Count probability multiplied by the common denominator to the sample size. -/
def integralCountMass (n a b : ℕ) (r k : Fin (n + 1)) : ℕ :=
  (List.ofFn fun i : Fin (k.val + 1) =>
    integralBinomial r.val a b i.val * integralBinomial (n - r.val) b a (k.val - i.val)).sum

private theorem integralCountMass_def (n a b : ℕ) (r k : Fin (n + 1)) :
    integralCountMass n a b r k = ∑ ij ∈ Finset.antidiagonal k.val,
      integralBinomial r.val a b ij.1 * integralBinomial (n - r.val) b a ij.2 := by
  unfold integralCountMass
  rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i =>
    integralBinomial r.val a b i * integralBinomial (n - r.val) b a (k.val - i)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      integralBinomial r.val a b i * integralBinomial (n - r.val) b a j)]

private theorem binomialCountMass_mul_divisor (n a b k : ℕ) (h : a + b ≠ 0) :
    binomialCountMass n ((a : ℝ) / (a + b : ℕ)) k * ((a + b : ℕ) : ℝ)^n =
      integralBinomial n a b k := by
  have hd : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h
  rw [integralBinomial_def, binomialCountMass]
  by_cases hk : k ≤ n
  · have hh : 1 - (a : ℝ) / (a + b : ℕ) = (b : ℝ) / (a + b : ℕ) := by
      field_simp
      push_cast
      ring
    rw [hh, div_pow, div_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hp : ((a + b : ℕ) : ℝ) ^ n = ((a + b : ℕ) : ℝ) ^ k *
        ((a + b : ℕ) : ℝ) ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hp]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    simp

/-- Dividing the integer convolution by its common denominator recovers the actual count law. -/
theorem scalarMass_eq_integralCountMass (n a b : ℕ) (h : a + b ≠ 0)
    (r k : Fin (n + 1)) :
    scalarMass n (((a : ℝ) - b) / (a + b : ℕ)) r k =
      (integralCountMass n a b r k : ℝ) / ((a + b : ℕ) : ℝ)^n := by
  have hd : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h
  have hp : (1 + ((a : ℝ) - b) / (a + b : ℕ)) / 2 = (a : ℝ) / (a + b : ℕ) := by
    field_simp
    push_cast
    ring
  have hq : (1 - ((a : ℝ) - b) / (a + b : ℕ)) / 2 = (b : ℝ) / (a + b : ℕ) := by
    field_simp
    push_cast
    ring
  have heq : (a + b : ℕ) = b + a := Nat.add_comm _ _
  rw [scalarMass_eq_binomial_convolution, hp, hq, integralCountMass_def, Nat.cast_sum]
  apply (eq_div_iff (pow_ne_zero _ hd)).2
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Nat.cast_mul]
  have hpow : ((a + b : ℕ) : ℝ)^n = ((a + b : ℕ) : ℝ)^r.val *
      ((a + b : ℕ) : ℝ) ^ (n - r.val) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)]
  rw [hpow]
  calc
    _ = (binomialCountMass r.val ((a : ℝ) / (a + b : ℕ)) ij.1 * ((a + b : ℕ) : ℝ)^r.val) *
        (binomialCountMass (n - r.val) ((b : ℝ) / (b + a : ℕ)) ij.2 *
          ((b + a : ℕ) : ℝ)^(n - r.val)) := by rw [← heq]; ring
    _ = _ := by
      rw [binomialCountMass_mul_divisor r.val a b ij.1 h,
        binomialCountMass_mul_divisor (n - r.val) b a ij.2 (heq ▸ h)]

end Paper.ScalarRisk

