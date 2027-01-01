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

/-- Single shared phase is used in both coordinate comparisons. -/
theorem grid_phase_bit (y u : ℝ) (a h : ℕ) (ha : (a:ℝ) ≤ y)
    (hb : y < a+1) (hu : 0 ≤ u) (hv : u < 1) :
    (h:ℝ)+u < y ↔ h < a + if u < y-a then 1 else 0 := by
  split
  · rename_i h1
    constructor
    · intro h2
      exact_mod_cast (show (h:ℝ)<a+1 by linarith)
    · intro h2
      have hh : (h:ℝ) ≤ a := by exact_mod_cast (show h ≤ a by omega)
      linarith
  · rename_i h1
    simp only [Nat.add_zero]
    constructor
    · intro h2
      exact_mod_cast (show (h:ℝ)<a by linarith)
    · intro h2
      have hh : (h:ℝ)+1 ≤ a := by exact_mod_cast (show h+1 ≤ a by omega)
      linarith

theorem grid_phase_width (x y u : ℝ) (a b L : ℕ)
    (hb : x < a+1) (hc : (b:ℝ) ≤ y)
    (hw : y ≤ x+L) :
    b + (if u < y-b then 1 else 0) ≤ a + (if u < x-a then 1 else 0) + L := by
  have h : b ≤ a+L := by
    by_contra! ht
    have h' : (a:ℝ)+L+1 ≤ b := by exact_mod_cast (show a+L+1 ≤ b by omega)
    linarith
  split <;> split <;> try omega
  rename_i hy hx
  have he : b ≠ a+L := by
    intro e
    rw [e, Nat.cast_add] at hy
    linarith
  omega

theorem grid_phase_square (p : ℝ) :
    (1-p)*(-p)^2+p*(1-p)^2 ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]

theorem grid_phase_mse (I : Finset ℕ) (p y : ℕ → ℝ) (t a : ℝ)
    (h : ∑ i ∈ I, p i*(y i-t) = 0) (mass : ∑ i ∈ I, p i = 1) :
    ∑ i ∈ I, p i*(y i-a)^2 = (∑ i ∈ I, p i*(y i-t)^2)+(t-a)^2 := by
  calc
    _ = ∑ i ∈ I, (p i*(y i-t)^2 + 2*(t-a)*(p i*(y i-t)) + (t-a)^2*p i) := by
      apply sum_congr rfl
      intros
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h, mass]; ring

/-- Lower certificate after combining near-risk and global mean equations. -/
theorem grid_price (A B g : ℝ) (ha : 0 < A) :
    2*B*g - A*g^2 ≤ B^2/A := by
  apply (le_div_iff₀ ha).2
  nlinarith [sq_nonneg (A*g-B)]

theorem grid_certificate (I : Finset ℕ) (A B g w : ℕ → ℝ) (M Q risk cap : ℝ)
    (ha : ∀ i ∈ I, 0 < A i) (hw : ∀ i ∈ I, 0 ≤ w i)
    (mean : ∑ i ∈ I, w i*(2*B i*g i) = 2*M)
    (err : ∑ i ∈ I, w i*(A i*g i^2) ≤ risk+Q)
    (cost : ∑ i ∈ I, w i*(B i^2/A i) ≤ cap) :
    2*M-Q-cap ≤ risk := by
  have h := sum_le_sum (s := I) (fun i hi =>
    mul_le_mul_of_nonneg_left (grid_price (A i) (B i) (g i) (ha i hi)) (hw i hi))
  simp only [mul_sub, sum_sub_distrib,mean] at h
  linarith

theorem grid_convex_price (I : Finset ℕ) (p f : ℕ → ℝ) (t : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (mass : ∑ i ∈ I, p i = 1) (hf : ∀ i ∈ I, f i ≤ t) :
    ∑ i ∈ I, p i*f i ≤ t := by
  calc
    _ ≤ ∑ i ∈ I, p i*t := sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (hf i hi) (hp i hi))
    _ = t := by rw [← sum_mul,mass,one_mul]

end Dropout

#print axioms Dropout.grid_phase_bit
#print axioms Dropout.grid_phase_width
#print axioms Dropout.grid_phase_square
#print axioms Dropout.grid_phase_mse
#print axioms Dropout.grid_price
#print axioms Dropout.grid_certificate
#print axioms Dropout.grid_convex_price
