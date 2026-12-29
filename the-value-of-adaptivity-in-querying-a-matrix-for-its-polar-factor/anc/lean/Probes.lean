import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

open Finset
namespace Polar
noncomputable section
/- Frobenius coordinates. traceTerm F J expands tr ((F^T J)^2).
   The frame hypothesis is the entrywise resolution of the identity.
   Orthogonality of the unobserved basis to each other is not needed
   once the observed and missing families satisfy that resolution. -/
variable {I : Type*} [Fintype I]

def pairing (F J : I → I → ℝ) := ∑ i, ∑ a, F i a * J i a

def traceTerm (F J : I → I → ℝ) :=
  ∑ i, ∑ a, ∑ j, ∑ b, F i a * F j b * (J i b * J j a)

def atom (u v : I → ℝ) (i a : I) := u i * v a

theorem trace_atom (F : I → I → ℝ) (u v : I → ℝ) :
    traceTerm F (atom u v) = (pairing F (atom u v))^2 := by
  unfold pairing traceTerm atom
  rw [sq, sum_mul]
  apply sum_congr rfl; intro i _
  rw [sum_mul]
  apply sum_congr rfl; intro a _
  rw [mul_sum]
  apply sum_congr rfl; intro j _
  rw [mul_sum]
  apply sum_congr rfl; intro b _
  ring

lemma rotate_sum {K : Type*} [Fintype K] (f : K → I → I → I → I → ℝ) :
    (∑ k, ∑ i, ∑ a, ∑ j, ∑ b, f k i a j b) =
    ∑ i, ∑ a, ∑ j, ∑ b, ∑ k, f k i a j b := by
  rw [sum_comm]
  apply sum_congr rfl; intro i _; rw [sum_comm]
  apply sum_congr rfl; intro a _; rw [sum_comm]
  apply sum_congr rfl; intro j _; rw [sum_comm]

variable {K L : Type*} [Fintype K] [Fintype L] [DecidableEq I]

theorem trace_complete (F : I → I → ℝ) (P : K → I → I → ℝ) (J : L → I → I → ℝ)
    (complete : ∀ i b j a,
      (∑ k, P k i b * P k j a) + (∑ l, J l i b * J l j a) =
        if i = j then (if b = a then (1:ℝ) else 0) else 0) :
    (∑ k, traceTerm F (P k)) + (∑ l, traceTerm F (J l)) = ∑ i, ∑ a, (F i a)^2 := by
  unfold traceTerm
  rw [rotate_sum, rotate_sum (fun l i a j b => F i a * F j b * (J l i b * J l j a))]
  simp only [← sum_add_distrib, ← mul_sum, ← mul_add, complete]
  simp [mul_ite, sq]

theorem missing_trace (F : I → I → ℝ) (u v : K → I → ℝ) (J : L → I → I → ℝ)
    (complete : ∀ i b j a,
      (∑ k, atom (u k) (v k) i b * atom (u k) (v k) j a) +
        (∑ l, J l i b * J l j a) =
        if i = j then (if b = a then (1:ℝ) else 0) else 0) :
    (∑ l, traceTerm F (J l)) ≤ ∑ i, ∑ a, (F i a)^2 := by
  have ht := trace_complete F (fun k => atom (u k) (v k)) J complete
  simp only [trace_atom] at ht
  rw [← ht]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

theorem signed_probe (F : I → I → ℝ) (i j : I) :
    pairing F (atom (fun k => (if k=i then 1 else 0) + (if k=j then 1 else 0))
      (fun k => (if k=j then 1 else 0) - (if k=i then 1 else 0))) - F j j + F i i =
        F i j - F j i := by
  simp [pairing,atom, mul_add, mul_sub, mul_ite, sum_add_distrib,
    sum_sub_distrib]
  ring

theorem measured_pair (x y : ℝ) :
    let d := (x-y)/2
    let s := (x+y)/2
    d+s=x ∧ -d+s=y ∧ 2*d^2+2*s^2=x^2+y^2 ∧ d*s+(-d)*s=0 := by
  simp only
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- Restoration drift estimate with no assumptions on row ordering left implicit. -/
theorem width_envelope (w d t : ℝ) (hw : 0 ≤ w) (ht : 0 ≤ t) (sq : t^2=d) :
    min (w^2) d ≤ t*w := by
  rcases le_total w t with h|h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

theorem block_sandwich_upper (d s x y : ℝ) (h : 0 < d+s) :
    x*y - (d+s)*y^2/2 ≤ x^2/(2*(d+s)) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith only [sq_nonneg (x-(d+s)*y)]

theorem two_batch_count (p t h : ℕ) (ht : t ≤ p) (hc : h*t ≤ p) :
    let m := min (t/4) ((p-t)/h)
    let n := p - h*m
    t ≤ n ∧ 4*m ≤ t ∧ h*t ≤ p ∧ h*m*t+n*t=p*t := by
  dsimp only
  let m := min (t/4) ((p-t)/h)
  have hm : h*m ≤ p-t :=
    (Nat.mul_le_mul_left h (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have hw : 4*m ≤ t :=
    (Nat.mul_le_mul_left 4 (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  have hn : t ≤ p - h*m := by omega
  refine ⟨hn, hw, hc, ?_⟩
  rw [← Nat.add_mul, Nat.add_sub_of_le (hm.trans (Nat.sub_le _ _))]

theorem active_stage (n t m : ℕ) (ht : 0 < t) (h : 2*t ≤ n) (hm : m ≤ t) :
    let k := n/t
    k*m ≤ n ∧ n*m ≤ 2*(k*m)*t := by
  have ha := Nat.lt_div_mul_self ht (show t ≤ n by omega)
  have hb : n ≤ 2*(n/t*t) := by omega
  exact ⟨(Nat.mul_le_mul_left _ hm).trans (Nat.div_mul_le_self n t),
    (Nat.mul_le_mul_right m hb).trans_eq (by ring)⟩

end
end Polar

#print axioms Polar.trace_atom
#print axioms Polar.rotate_sum
#print axioms Polar.trace_complete
#print axioms Polar.missing_trace
#print axioms Polar.signed_probe
#print axioms Polar.measured_pair
#print axioms Polar.width_envelope
#print axioms Polar.block_sandwich_upper
#print axioms Polar.two_batch_count
#print axioms Polar.active_stage
