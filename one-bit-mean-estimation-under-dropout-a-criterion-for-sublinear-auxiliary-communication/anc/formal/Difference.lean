import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
open Finset
set_option maxHeartbeats 1200000
noncomputable section
namespace Dropout

/-- Signed score values, for success and failure respectively. -/
def u (p z : ℝ) := -z/p
def v (p z : ℝ) := z/(1-p)
def variance (p z : ℝ) := z^2/(p*(1-p))

theorem likelihood_bits {p : ℝ} (hp : 0 < p) (hq : p < 1) (z t : ℝ) :
    p*(1+t*u p z) = p-t*z ∧
    (1-p)*(1+t*v p z) = 1-(p-t*z) ∧
    p*u p z + (1-p)*v p z = 0 ∧
    p*(u p z)^2 + (1-p)*(v p z)^2 = variance p z := by
  have h : 0 < 1-p := by linarith
  unfold u v variance
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- E[f(L,D)] under independent Bernoulli(p) draws, where L is the product
    likelihood ratio at step t, D the sum of scores. No distributional
    independence axiom: the two branches are unfolded for each bit. -/
def trial (p t : ℝ) : List ℝ → (ℝ → ℝ → ℝ) → ℝ
  | [], f => f 1 0
  | z::zs, f => trial p t zs (fun l d =>
      p*f (l*(1+t*u p z)) (d+u p z) + (1-p)*f (l*(1+t*v p z)) (d+v p z))

theorem linear_trial (p t : ℝ) (zs : List ℝ) (f g : ℝ → ℝ → ℝ) (b : ℝ) :
    trial p t zs (fun l d => f l d + b*g l d) =
      trial p t zs f + b*trial p t zs g := by
  induction zs generalizing f g with
  | nil => rfl
  | cons z zs ih =>
    simp only [trial]
    rw [← ih]
    congr 1
    funext l d
    ring

theorem step_sq {p : ℝ} (hp : 0 < p) (hq : p < 1) (z A B : ℝ) :
    p*(A+B*u p z)^2 + (1-p)*(A+B*v p z)^2 = A^2+variance p z*B^2 := by
  obtain ⟨_,_,hc,hv⟩ := likelihood_bits hp hq z 0
  rw [← hv]
  linear_combination (2*A*B)*hc

def firstErr (p t : ℝ) (xs : List ℝ) := trial p t xs (fun l _ => (l-1)^2)
def diffErr (p t : ℝ) (xs : List ℝ) := trial p t xs (fun l d => (l-1-t*d)^2)

theorem trial_one {p : ℝ} (hp : 0 < p) (hq : p < 1) (t : ℝ) (xs : List ℝ) :
    trial p t xs (fun l _ => 2*l-1) = 1 := by
  induction xs with
  | nil => norm_num [trial]
  | cons z zs ih =>
    rw [trial]
    refine Eq.trans ?_ ih
    congr 1
    funext l d
    linear_combination (2*l*t)*(likelihood_bits hp hq z t).2.2.1

theorem first_step {p : ℝ} (hp : 0 < p) (hq : p < 1) (t z : ℝ) (xs : List ℝ) :
    firstErr p t (z::xs) = firstErr p t xs +
       (variance p z*t^2)*(firstErr p t xs+1) := by
  have hL : trial p t xs (fun l _ => l^2) = firstErr p t xs + 1 := by
    have h := linear_trial p t xs (fun l _ => (l-1)^2) (fun l _ => 2*l-1) 1
    rw [trial_one hp hq,one_mul] at h
    unfold firstErr
    rw [← h]
    congr 1
    funext l d
    ring
  rw [← hL]
  unfold firstErr
  rw [trial,← linear_trial]
  congr 1
  funext l d
  convert step_sq hp hq z (l-1) (l*t) using 1 <;> ring

theorem diff_step {p : ℝ} (hp : 0 < p) (hq : p < 1) (t z : ℝ) (xs : List ℝ) :
    diffErr p t (z::xs) = diffErr p t xs +
       (variance p z*t^2)*firstErr p t xs := by
  unfold diffErr firstErr
  rw [trial, ← linear_trial]
  congr 1
  funext l d
  convert step_sq hp hq z (l-1-t*d) ((l-1)*t) using 1 <;> ring

theorem small_step {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (t C : ℝ) (hc : 0 ≤ C) (xs : List ℝ)
    (hv : ∀ z ∈ xs, variance p z ≤ C)
    (ht : 2*(xs.length:ℝ)*(C*t^2) ≤ 1) :
    firstErr p t xs ≤ 2*(xs.length:ℝ)*(C*t^2) ∧
    diffErr p t xs ≤ (xs.length:ℝ)^2*(C*t^2)^2 := by
  induction xs with
  | nil => simp [firstErr,diffErr,trial]
  | cons z zs ih =>
    rw [List.length_cons,Nat.cast_add_one] at ht ⊢
    have hu : 0 ≤ C*t^2 := by positivity
    have hi : 2*(zs.length:ℝ)*(C*t^2) ≤ 1 := by linarith
    obtain ⟨ia,ib⟩ := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hi
    have hc' : 0 ≤ 1-p := by linarith
    have ha : 0 ≤ variance p z*t^2 := by unfold variance; positivity
    have hb := mul_le_mul_of_nonneg_right (hv z (by simp)) (sq_nonneg t)
    rw [first_step hp hq,diff_step hp hq]
    constructor
    · have h := mul_le_mul_of_nonneg_left (show firstErr p t zs+1 ≤ 2 by linarith) ha
      linarith
    · have h := mul_le_mul ia hb ha (by positivity)
      nlinarith [sq_nonneg (C*t^2)]

/-- L² error of the forward difference, valid for a list of any length.
    A factor depending on the fixed window may be absorbed into C. -/
theorem difference_L2 {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (t C : ℝ) (hc : 0 ≤ C) (xs : List ℝ)
    (hv : ∀ z ∈ xs, variance p z ≤ C)
    (ht : 2*(xs.length:ℝ)*(C*t^2) ≤ 1) :
    diffErr p t xs / t^2 ≤ (xs.length:ℝ)^2*C^2*t^2 := by
  by_cases hz : t=0
  · simp [hz]
  rw [div_le_iff₀ (sq_pos_of_ne_zero hz)]
  refine (small_step hp hq t C hc xs hv ht).2.trans (le_of_eq ?_)
  ring

/-- The trivial bound in the remaining part of the small-step range. -/
theorem join_cutoff {m C t : ℝ} (ht : 0 < t) (hb : 1 ≤ 2*m*(C*t^2)) :
    1/t^2 ≤ 4*C^2*m^2*t^2 := by
  rw [div_le_iff₀ (by positivity : 0 < t^2)]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hb 2
  nlinarith

end Dropout

#print axioms Dropout.likelihood_bits
#print axioms Dropout.linear_trial
#print axioms Dropout.step_sq
#print axioms Dropout.trial_one
#print axioms Dropout.first_step
#print axioms Dropout.diff_step
#print axioms Dropout.small_step
#print axioms Dropout.difference_L2
#print axioms Dropout.join_cutoff
