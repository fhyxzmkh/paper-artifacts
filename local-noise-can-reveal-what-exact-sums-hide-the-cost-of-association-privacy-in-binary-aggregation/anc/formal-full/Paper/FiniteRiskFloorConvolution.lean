import Paper.FiniteRiskPackedRows
import Mathlib.Algebra.Polynomial.CoeffList

open scoped BigOperators
open Polynomial

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Paper.ScalarRisk

/-- Horner evaluation of the list of nonnegative polynomial coefficients. -/
def packMassList (B : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun x acc => x+B*acc) 0

theorem packMassList_eq (B : ℕ) (xs : List ℕ) :
    packMassList B xs = (ofCoeffList xs).eval B := by
  induction xs with
  | nil => simp [packMassList]
  | cons x xs ih =>
    simpa [packMassList, Polynomial.ofCoeffList_cons] using
      congrArg (fun v : ℕ => x+B*v) ih

noncomputable def floorConvolvedMass (x y : List ℕ) (k : ℕ) : ℕ :=
  (ofCoeffList x * ofCoeffList y).coeff k

theorem floorConvolvedMass_scaled_le {n a b S : ℕ} (r k : Fin (n+1)) (x y : List ℕ)
    (hx : ∀ i, (a+b)^r.val * x.getD i 0 ≤ S*binomialNumerator r.val a b i)
    (hy : ∀ i, (b+a)^(n-r.val) * y.getD i 0 ≤ S*binomialNumerator (n-r.val) b a i) :
    (a+b)^n * floorConvolvedMass x y k.val ≤ S^2 * integralCountMass n a b r k := by
  have hpow : (a+b)^n = (a+b)^r.val * (b+a)^(n-r.val) := by
    rw [Nat.add_comm b a, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)]
  rw [floorConvolvedMass, Polynomial.coeff_mul, integralCountMass_antidiagonal]
  simp only [Finset.mul_sum, Polynomial.coeff_ofCoeffList]
  apply Finset.sum_le_sum
  intro i _
  calc
    (a+b)^n * (x.getD i.1 0 * y.getD i.2 0) =
        ((a+b)^r.val*x.getD i.1 0) * ((b+a)^(n-r.val)*y.getD i.2 0) := by rw [hpow]; ring
    _ ≤ (S*binomialNumerator r.val a b i.1) *
        (S*binomialNumerator (n-r.val) b a i.2) := Nat.mul_le_mul (hx _) (hy _)
    _ = S^2 * (binomialNumerator r.val a b i.1 * binomialNumerator (n-r.val) b a i.2) := by ring

theorem floorConvolvedMass_total_le {n a b S : ℕ} (hab : 0 < a+b) (r : Fin (n+1)) (x y : List ℕ)
    (hx : ∀ i, (a+b)^r.val * x.getD i 0 ≤ S*binomialNumerator r.val a b i)
    (hy : ∀ i, (b+a)^(n-r.val) * y.getD i 0 ≤ S*binomialNumerator (n-r.val) b a i) :
    (∑ k : Fin (n+1), floorConvolvedMass x y k.val) ≤ S^2 := by
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hab n)
  calc
    (a+b)^n * (∑ k : Fin (n+1), floorConvolvedMass x y k.val) ≤
        S^2 * (∑ k, integralCountMass n a b r k) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => floorConvolvedMass_scaled_le r k x y hx hy
    _ = (a+b)^n * S^2 := by rw [integralCountMass_total, Nat.mul_comm]

/-- The convolution is small enough to extract its coefficients using fixed-width digits. -/
def floorPackedRow (n width : ℕ) (x y : List ℕ) : List ℕ :=
  let B := (2 : ℕ)^width
  let z := packMassList B x * packMassList B y
  List.ofFn fun k : Fin (n+1) => (z >>> (width*k.val)) &&& (B-1)

theorem degree_ofCoeffList_le (m : ℕ) (xs : List ℕ) (h : xs.length ≤ m+1) :
    (ofCoeffList xs).natDegree ≤ m := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl



theorem packMassList_mul_eq_sum {n : ℕ} (B : ℕ) (r : Fin (n+1)) (x y : List ℕ)
    (hx : x.length ≤ r.val+1) (hy : y.length ≤ n-r.val+1) :
    packMassList B x * packMassList B y =
      ∑ j : Fin (n+1), floorConvolvedMass x y j.val * B^j.val := by
  rw [packMassList_eq, packMassList_eq, ← Polynomial.eval_mul]
  let P := ofCoeffList x * ofCoeffList y
  have hDeg : P.natDegree ≤ n := natDegree_mul_le.trans <|
    (Nat.add_le_add (degree_ofCoeffList_le r.val x hx)
      (degree_ofCoeffList_le (n-r.val) y hy)).trans (by omega)
  change P.eval B = _
  rw [Polynomial.as_sum_range' P (n+1) (by omega), Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  exact (Fin.sum_univ_eq_sum_range (fun j => P.coeff j * B^j) (n+1)).symm


theorem floorPackedRow_eq {n width : ℕ} (r : Fin (n+1)) (x y : List ℕ)
    (hx : x.length ≤ r.val+1) (hy : y.length ≤ n-r.val+1)
    (hw₀ : 0 < width) (hw : (∑ k : Fin (n+1), floorConvolvedMass x y k.val) < 2^width) :
    floorPackedRow n width x y = List.ofFn (fun k : Fin (n+1) => floorConvolvedMass x y k.val) := by
  simp only [floorPackedRow]
  apply congrArg List.ofFn
  funext k
  rw [packedDigit_eq, packMassList_mul_eq_sum _ r x y hx hy]
  exact packedFiniteDigit_eq width _ hw hw₀ k

end Paper.ScalarRisk




