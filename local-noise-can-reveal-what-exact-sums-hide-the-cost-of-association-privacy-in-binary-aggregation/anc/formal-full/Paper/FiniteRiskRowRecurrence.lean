import Paper.FiniteRiskInteger
import Mathlib.Algebra.Polynomial.Coeff

open scoped BigOperators
open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace Paper.ScalarRisk

def binomialNumerator (n a b k : ℕ) : ℕ := n.choose k * a^k * b^(n-k)
private noncomputable def bitPolynomial (a b : ℕ) : ℕ[X] := C b + C a * X

private theorem bitPolynomial_pow_coeff (n a b k : ℕ) :
    ((bitPolynomial a b)^n).coeff k = binomialNumerator n a b k := by
  have he : (bitPolynomial a b)^n = ∑ i ∈ Finset.range (n+1), C (binomialNumerator n a b i) * X^i := by
    rw [bitPolynomial, add_comm (C b), add_pow]
    apply Finset.sum_congr rfl
    intro i _
    simp only [binomialNumerator, mul_pow, map_mul, map_pow]
    have hc : ((n.choose i : ℕ) : ℕ[X]) = C (n.choose i) :=
      (Polynomial.C_eq_natCast (R := ℕ) (n.choose i)).symm
    rw [hc]
    ring
  rw [he, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · have hk : n < k := by omega
    simp [binomialNumerator, Nat.choose_eq_zero_of_lt hk]

private noncomputable def countNumeratorPolynomial (n a b r : ℕ) : ℕ[X] :=
  (bitPolynomial a b)^r * (bitPolynomial b a)^(n-r)

private theorem integralCountMass_eq_coeff (n a b : ℕ) (r k : Fin (n+1)) :
    integralCountMass n a b r k = (countNumeratorPolynomial n a b r.val).coeff k.val := by
  have he (n a b k : ℕ) : (if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0) *
      a^k * b^(n-k) = binomialNumerator n a b k := by
    unfold binomialNumerator
    split
    · rw [Nat.choose_eq_factorial_div_factorial ‹k ≤ n›]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ‹¬k ≤ n›)]
  rw [integralCountMass, List.sum_ofFn]
  change (∑ i : Fin (k.val+1),
      ((if i.val ≤ r.val then r.val.factorial / (i.val.factorial * (r.val-i.val).factorial) else 0)
        * a^i.val * b^(r.val-i.val)) *
      ((if k.val-i.val ≤ n-r.val then (n-r.val).factorial / ((k.val-i.val).factorial *
        (n-r.val-(k.val-i.val)).factorial) else 0) * b^(k.val-i.val) * a^(n-r.val-(k.val-i.val)))) = _
  simp only [he, countNumeratorPolynomial, coeff_mul, bitPolynomial_pow_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun i => binomialNumerator r.val a b i *
    binomialNumerator (n-r.val) b a (k.val-i)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => binomialNumerator r.val a b i *
      binomialNumerator (n-r.val) b a j)]

private theorem successiveCountPolynomial {n r : ℕ} (a b : ℕ) (hr : r < n) :
    bitPolynomial b a * countNumeratorPolynomial n a b (r+1) =
      bitPolynomial a b * countNumeratorPolynomial n a b r := by
  have h : n-r = n-(r+1)+1 := by omega
  simp only [countNumeratorPolynomial, h, pow_succ]
  ring

private theorem bitPolynomial_mul_coeff_zero (a b : ℕ) (P : ℕ[X]) :
    (bitPolynomial a b * P).coeff 0 = b * P.coeff 0 := by
  simp [bitPolynomial, add_mul, mul_assoc]

private theorem bitPolynomial_mul_coeff_succ (a b : ℕ) (P : ℕ[X]) (k : ℕ) :
    (bitPolynomial a b * P).coeff (k+1) = b * P.coeff (k+1) + a * P.coeff k := by
  simp [bitPolynomial, add_mul, mul_assoc]

/-- An input count row can be generated linearly from the preceding input count row. -/
theorem integralCountMass_consecutive (n a b : ℕ) (r : Fin n) (k : Fin n) :
    a * integralCountMass n a b r.succ k.succ + b * integralCountMass n a b r.succ k.castSucc =
      b * integralCountMass n a b r.castSucc k.succ + a * integralCountMass n a b r.castSucc k.castSucc := by
  have h := congrArg (fun P : ℕ[X] => P.coeff (k.val+1)) (successiveCountPolynomial a b r.isLt)
  simpa only [bitPolynomial_mul_coeff_succ, integralCountMass_eq_coeff,
    Fin.val_succ, Fin.val_castSucc] using h

theorem integralCountMass_consecutive_start (n a b : ℕ) (r : Fin n) :
    a * integralCountMass n a b r.succ 0 = b * integralCountMass n a b r.castSucc 0 := by
  have h := congrArg (fun P : ℕ[X] => P.coeff 0) (successiveCountPolynomial a b r.isLt)
  simpa only [bitPolynomial_mul_coeff_zero, integralCountMass_eq_coeff,
    Fin.val_zero, Fin.val_succ, Fin.val_castSucc] using h

theorem integralCountMass_startRow (n a b : ℕ) (k : Fin (n+1)) :
    integralCountMass n a b 0 k = binomialNumerator n b a k.val := by
  simp [integralCountMass_eq_coeff, countNumeratorPolynomial, bitPolynomial_pow_coeff]

theorem integralCountMass_lastRow (n a b : ℕ) (k : Fin (n+1)) :
    integralCountMass n a b (Fin.last n) k = binomialNumerator n a b k.val := by
  simp [integralCountMass_eq_coeff, countNumeratorPolynomial, bitPolynomial_pow_coeff]

/-- Produce each successive row by one exact natural division per output count. -/
def nextIntegralMassRow (a b : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | prev, next, x :: xs =>
      let y := (b*x + a*prev - b*next) / a
      y :: nextIntegralMassRow a b x y xs

theorem nextIntegralMassRow_ofFn (a b : ℕ) (ha : 0 < a)
    (old new : ℕ → ℕ) (N i p q : ℕ)
    (hStart : a * new i + b * q = b * old i + a * p)
    (hNext : ∀ k, i ≤ k → k+1 < i+N → a * new (k+1) + b * new k = b * old (k+1) + a * old k) :
    nextIntegralMassRow a b p q (List.ofFn (fun j : Fin N => old (i+j.val))) =
      List.ofFn (fun j : Fin N => new (i+j.val)) := by
  induction N generalizing i p q with
  | zero => rfl
  | succ N ih =>
    have he : (b*old i + a*p - b*q) / a = new i := by
      rw [← hStart, Nat.add_sub_cancel, mul_comm, Nat.mul_div_cancel _ ha]
    simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero, nextIntegralMassRow, he]
    congr 1
    have ho : (fun j : Fin N => old (i + (j.val + 1))) = fun j => old (i + 1 + j.val) := by
      funext j
      congr 1
      omega
    have hn : (fun j : Fin N => new (i + (j.val + 1))) = fun j => new (i + 1 + j.val) := by
      funext j
      congr 1
      omega
    rw [ho, hn]
    cases N with
    | zero => rfl
    | succ N =>
      exact ih (i+1) (old i) (new i) (hNext i le_rfl (by omega)) (fun k hk hk' => hNext k (by omega) (by omega))



/-- Evaluating at an integer base packs the exact count coefficients in increasing powers. -/
theorem countNumerator_eval_eq_sum (n a b B : ℕ) (r : Fin (n+1)) :
    ((b + a*B)^r.val * (a + b*B)^(n-r.val)) =
      ∑ k : Fin (n+1), integralCountMass n a b r k * B^k.val := by
  let p := countNumeratorPolynomial n a b r.val
  have hbit (x y : ℕ) : (bitPolynomial x y).natDegree ≤ 1 := by
    have hmul := natDegree_C_mul_le x (X : ℕ[X])
    unfold bitPolynomial
    apply (natDegree_add_le _ _).trans
    simpa only [natDegree_C, natDegree_X, max_le_iff, zero_le, true_and, natDegree_X] using hmul
  have hDeg : p.natDegree ≤ n := by
    unfold p countNumeratorPolynomial
    have h₁ : ((bitPolynomial a b)^r.val).natDegree ≤ r.val := by
      apply natDegree_pow_le.trans
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left r.val (hbit a b)
    have h₂ : ((bitPolynomial b a)^(n-r.val)).natDegree ≤ n-r.val := by
      apply natDegree_pow_le.trans
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n-r.val) (hbit b a)
    exact natDegree_mul_le.trans ((Nat.add_le_add h₁ h₂).trans (by omega))
  have hEval : p.eval B = (b+a*B)^r.val * (a+b*B)^(n-r.val) := by
    simp [p, countNumeratorPolynomial, bitPolynomial]
  rw [← hEval, Polynomial.as_sum_range' p (n+1) (Nat.lt_succ_of_le hDeg), Polynomial.eval_finsetSum]
  simp only [integralCountMass_eq_coeff, Polynomial.eval_monomial]
  exact (Fin.sum_univ_eq_sum_range (fun i => p.coeff i * B^i) (n+1)).symm

theorem integralCountMass_total (n a b : ℕ) (r : Fin (n+1)) :
    (∑ k : Fin (n+1), integralCountMass n a b r k) = (a+b)^n := by
  have h := (countNumerator_eval_eq_sum n a b 1 r).symm
  simp only [Nat.mul_one, one_pow] at h
  rw [h, Nat.add_comm b a, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)]



theorem binomialNumerator_succ_zero (m a b : ℕ) :
    binomialNumerator (m+1) a b 0 = b * binomialNumerator m a b 0 := by
  simp only [← bitPolynomial_pow_coeff, pow_succ', bitPolynomial_mul_coeff_zero]

theorem binomialNumerator_succ_succ (m a b k : ℕ) :
    binomialNumerator (m+1) a b (k+1) =
      b * binomialNumerator m a b (k+1) + a * binomialNumerator m a b k := by
  simp only [← bitPolynomial_pow_coeff, pow_succ', bitPolynomial_mul_coeff_succ]

theorem integralCountMass_antidiagonal (n a b : ℕ) (r k : Fin (n+1)) :
    integralCountMass n a b r k =
      ∑ i ∈ Finset.antidiagonal k.val,
        binomialNumerator r.val a b i.1 * binomialNumerator (n-r.val) b a i.2 := by
  simp only [integralCountMass_eq_coeff, countNumeratorPolynomial, Polynomial.coeff_mul,
    bitPolynomial_pow_coeff]

theorem binomialNumerator_total (m a b : ℕ) :
    (∑ k : Fin (m+1), binomialNumerator m a b k.val) = (a+b)^m := by
  simpa only [integralCountMass_lastRow] using integralCountMass_total m a b (Fin.last m)


end Paper.ScalarRisk






