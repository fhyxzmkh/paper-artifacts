import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
open Finset
set_option maxHeartbeats 1200000
noncomputable section
namespace Dropout

/-- Centered component of the derivative of a count table. -/
theorem pair_center {ι : Type*} (I : Finset ι) (z d : ι → ℝ) (a : ℝ)
    (ha : ∑ i ∈ I, z i = I.card*a) :
    (∑ i ∈ I, ∑ j ∈ I, (z i-z j)*(d i-d j)) =
      (2*I.card:ℝ) * (∑ i ∈ I, (z i-a)*d i) := by
  simp_rw [sub_mul, mul_sub, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul, ha]
  ring

/-- The two partial differences when the other m-2 bits have already
    been averaged out. Valid also for tied coordinates. -/
theorem pair_diff (p t a b h0 h1 h2 : ℝ) :
    let d := fun q => (1-q)*(h1-h0)+q*(h2-h1)
    d (p-t*b) - d (p-t*a) = t*(a-b)*(h2-2*h1+h0) := by
  dsimp
  ring

theorem pair_identity {ι : Type*} (I : Finset ι) (z d H : ι → ℝ)
    (K : ι → ι → ℝ) (a t : ℝ)
    (ha : ∑ i ∈ I, z i = I.card*a) (hn : 0 < I.card)
    (hd : ∀ i ∈ I, ∀ j ∈ I, d i-d j = t*(z i-z j)*K i j)
    (hder : ∀ i ∈ I, H i = -z i*d i) :
    (∑ i ∈ I, H i) = -a*(∑ i ∈ I, d i) -
      t/(2*I.card) * ∑ i ∈ I, ∑ j ∈ I, (z i-z j)^2*K i j := by
  have hh := pair_center I z d a ha
  have he : (∑ i ∈ I, ∑ j ∈ I, (z i-z j)*(d i-d j)) =
      t*(∑ i ∈ I, ∑ j ∈ I, (z i-z j)^2*K i j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hd i hi j hj]
    ring
  rw [he] at hh
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum] at hh
  rw [sum_congr rfl hder]
  simp only [neg_mul, sum_neg_distrib]
  have hp : (0:ℝ) < I.card := by exact_mod_cast hn
  field_simp
  linarith

/-- One centered score removes one Bernoulli weight. -/
theorem score_difference {q : ℝ} (hq : 0 < q) (hr : q < 1) (x y : ℝ) :
    (1-q)*(-1/(1-q))*x + q*(1/q)*y = y-x := by
  have h : 0 < 1-q := by linarith
  field_simp
  ring

/-- Orthogonal expansion for ordered pairs. Both orientations are allowed. -/
theorem pair_energy {ι Ω : Type*} [DecidableEq ι] (I : Finset ι) (A : Finset Ω)
    (p : Ω → ℝ) (U : ι → ι → Ω → ℝ) (V : ι → ι → ℝ)
    (gram : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I,
      (∑ x ∈ A, p x * (U i j x * U k l x)) =
      (if k=i then if l=j then V i j else 0 else 0) +
      (if k=j then if l=i then V i j else 0 else 0)) :
    (∑ x ∈ A, p x * (∑ i ∈ I, ∑ j ∈ I, U i j x)^2) =
      2 * ∑ i ∈ I, ∑ j ∈ I, V i j := by
  have expand (f : ι → ι → ℝ) :
      (∑ i ∈ I, ∑ j ∈ I, f i j)^2 =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l ∈ I, f i j * f k l := by
    rw [sq]
    simp only [sum_mul, mul_sum]
    simp only [mul_comm]
  simp_rw [fun x => expand (fun i j => U i j x),mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  have he (k) (hk : k ∈ I) :
      (∑ x ∈ A, ∑ l ∈ I, p x * (U i j x * U k l x)) =
        (if k=i then V i j else 0)+(if k=j then V i j else 0) := by
    rw [sum_comm, sum_congr rfl (gram i hi j hj k hk), sum_add_distrib]
    by_cases h : k=i <;> by_cases h' : k=j <;> simp [h,h',hi,hj]
  rw [sum_congr rfl he, sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left hi,ite_eq_left hj]
  ring

/-- D is a witness on the U component for the conditional residual.
    The cardinality m cancels, even when all m points lie in one cell. -/
theorem witness_bound {ι Ω : Type*} [DecidableEq ι] (I : Finset ι) (A : Finset Ω)
    (p : Ω → ℝ) (U : ι → ι → Ω → ℝ) (V : ι → ι → ℝ)
    (gram : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I,
      (∑ x ∈ A, p x * (U i j x * U k l x)) =
      (if k=i then if l=j then V i j else 0 else 0) +
      (if k=j then if l=i then V i j else 0 else 0))
    (k t c : ℝ) (hk : 0 < k) (hV : ∀ i ∈ I, ∀ j ∈ I, V i j ≤ 16*k^2)
    (hc : c^2 ≤ t^2/4) :
    let m : ℝ := I.card
    (1/k) * (∑ x ∈ A, p x * ((k*c/(2*m))*(∑ i ∈ I, ∑ j ∈ I, U i j x))^2)
      ≤ 2*k^3*t^2 := by
  intro m
  have hv : (∑ i ∈ I, ∑ j ∈ I, V i j) ≤ m^2*(16*k^2) := by
    refine (sum_le_sum (fun i hi => sum_le_sum (hV i hi))).trans ?_
    simp only [sum_const,nsmul_eq_mul]
    unfold m
    exact le_of_eq (by ring)
  have hf (x : Ω) : p x * ((k*c/(2*m))*(∑ i ∈ I, ∑ j ∈ I, U i j x))^2 =
      (k*c/(2*m))^2 * (p x*(∑ i ∈ I, ∑ j ∈ I, U i j x)^2) := by ring
  rw [sum_congr rfl (fun x _ => hf x), ← mul_sum, pair_energy I A p U V gram]
  by_cases hm : m=0
  · rw [hm]; simp; positivity
  calc
    _ ≤ 1/k*((k*c/(2*m))^2*(2*(m^2*(16*k^2)))) := by gcongr
    _ = 8*k^3*c^2 := by field_simp; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hc (pow_nonneg hk.le 3)]

/-- If the witness has the same first moments on all count tables, its
    second moment bounds the squared conditional mean. No atom denominator. -/
theorem witness_projection {Ω : Type*} (A : Finset Ω) (p W Z : Ω → ℝ)
    (hp : ∀ x ∈ A, 0 ≤ p x)
    (matchMom : ∑ x ∈ A, p x*(Z x*W x) = ∑ x ∈ A, p x*(Z x)^2) :
    (∑ x ∈ A, p x*(Z x)^2) ≤ ∑ x ∈ A, p x*(W x)^2 := by
  have hh : (∑ x ∈ A, p x*(Z x*W x))*2 ≤
      (∑ x ∈ A, p x*(Z x)^2) + ∑ x ∈ A, p x*(W x)^2 := by
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    nlinarith [mul_nonneg (hp x hx) (sq_nonneg (Z x-W x))]
  rw [matchMom] at hh
  linarith

end Dropout

#print axioms Dropout.pair_center
#print axioms Dropout.pair_diff
#print axioms Dropout.pair_identity
#print axioms Dropout.score_difference
#print axioms Dropout.pair_energy
#print axioms Dropout.witness_bound
#print axioms Dropout.witness_projection
