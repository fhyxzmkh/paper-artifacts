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

/-- All quantities here are doubled, so the hinge calculation is over integers. -/
def jump (r k w : ℤ) : ℤ :=
  (if r-1+w < k then 1 else 0) + (if r-1+w ≤ k then 1 else 0)
    - 2*(if r ≤ k then 1 else 0)

theorem swap_rank (r k w : ℤ) (hw : w = 0 ∨ w = 1) :
    jump r k w = (if w = 0 ∧ r = k+1 then 1 else 0)
               - (if w = 1 ∧ r = k then 1 else 0) := by
  unfold jump
  split_ifs <;> omega

/-- Both threshold outcomes are determined by the same client's cutoff. -/
def shift (j l c : ℤ) : ℤ :=
  (if l < j then 1 else 0) - ((if l ≤ c then 1 else 0) - (if j ≤ c then 1 else 0))

theorem swap_monotone (j l c : ℤ) : shift j l c = 0 ∨ shift j l c = 1 := by
  unfold shift
  split_ifs <;> omega

theorem one_rank (s : Finset ℤ) (k : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    (∑ r ∈ s, if P r ∧ r=k then (1:ℤ) else 0) ≤ 1 := by
  calc
    _ ≤ ∑ r ∈ s, if r=k then (1:ℤ) else 0 := by
      apply sum_le_sum
      intro r _
      split_ifs <;> omega
    _ ≤ 1 := by
      rw [sum_ite_eq']
      split <;> omega

theorem all_ranks (s : Finset ℤ) (k : ℤ) (w : ℤ → ℤ)
    (hw : ∀ r, w r=0 ∨ w r=1) :
    |∑ r ∈ s, jump r k (w r)| ≤ 1 := by
  simp_rw [fun r => swap_rank r k (w r) (hw r)]
  rw [sum_sub_distrib]
  have ha := one_rank s (k+1) (fun r => w r=0)
  have hb := one_rank s k (fun r => w r=1)
  have hp (b i : ℤ) : 0 ≤ ∑ r ∈ s, if w r=b ∧ r=i then (1:ℤ) else 0 :=
    sum_nonneg (by intros; split <;> omega)
  exact abs_le.mpr ⟨by linarith [hp 0 (k+1)], by linarith [hp 1 k]⟩

/-- From the coupling identity to the bias bound. A finite weighted law can
    encode all assignments and swaps at fixed cutoffs. -/
theorem midpoint_swap {Ω : Type} (A : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i) (h1 : ∑ i ∈ A, p i = 1)
    (ranks : Finset ℤ) (K : Ω → ℤ) (slot empty cut : Ω → ℤ → ℤ)
    (a S bias : ℝ) (ha : a ≤ 1) (hs : 0 < S)
    (id : bias = (1-a)/(2*S) * ∑ i ∈ A, p i *
      ((∑ r ∈ ranks, jump r (K i) (shift (slot i r) (empty i r) (cut i r)) : ℤ) : ℝ)) :
    |bias| ≤ (1-a)/(2*S) := by
  have h0 : 0 ≤ (1-a)/(2*S) := by have : 0 ≤ 1-a := sub_nonneg.mpr ha; positivity
  rw [id, abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left ?_ h0).trans (le_of_eq (mul_one _))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← h1]
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (hp i hi)]
  refine (mul_le_mul_of_nonneg_left ?_ (hp i hi)).trans (le_of_eq (mul_one _))
  exact_mod_cast all_ranks ranks (K i) (fun r => shift (slot i r) (empty i r) (cut i r))
    (fun r => swap_monotone _ _ _)

/-- Sharper than the paper's 3/4 at a single binary split. -/
theorem split_fraction (p x y z : ℝ)
    (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hx : |x| ≤ 1/16) (hy : |y| ≤ 1/16) (hz : |z| ≤ 1/16)
    (he : z = (1-2*p)/4+(p*x+(1-p)*y)/2) :
    p ≤ 11/16 ∧ 1-p ≤ 11/16 := by
  have x0 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 h0
  have x1 := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 h0
  have y0 := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 (sub_nonneg.mpr h1)
  have y1 := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (sub_nonneg.mpr h1)
  obtain ⟨h2,h3⟩ := abs_le.mp hz
  constructor <;> linarith

/-- A path to a cell carrying a large fraction has an imbalanced ancestor. -/
theorem concentration_path (m z y p : ℕ → ℝ) (h : ℕ) (θ : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hstep : ∀ i, m (i+1) = m i*p i ∨ m (i+1) = m i*(1-p i))
    (hsplit : ∀ i, z i = (1-2*p i)/4 + (p i*z (i+1)+(1-p i)*y i)/2 ∨
       z i = (1-2*p i)/4 + (p i*y i+(1-p i)*z (i+1))/2)
    (hθ : (3/4:ℝ)^h ≤ θ) (hb : θ*m 0 < m h) :
    (∃ i ≤ h, 1/16 < |z i|) ∨ (∃ i < h, 1/16 < |y i|) := by
  by_contra bad
  have hz (i) (hi : i ≤ h) : |z i| ≤ 1/16 := le_of_not_gt fun t => bad (.inl ⟨i,hi,t⟩)
  have hy (i) (hi : i < h) : |y i| ≤ 1/16 := le_of_not_gt fun t => bad (.inr ⟨i,hi,t⟩)
  have bound (i : ℕ) (hi : i ≤ h) : m i ≤ (3/4:ℝ)^i*m 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := hz i (by omega)
      have b := hz (i+1) hi
      have c := hy i hi
      have d : p i ≤ 11/16 ∧ 1-p i ≤ 11/16 := by
        rcases hsplit i with l|r
        · exact split_fraction _ _ _ _ (hp i).1 (hp i).2 b c a l
        · exact split_fraction _ _ _ _ (hp i).1 (hp i).2 c b a r
      rw [pow_succ]
      have e := ih (by omega)
      rcases hstep i with l|r
      · nlinarith [mul_le_mul_of_nonneg_left d.1 (hm i),hm i]
      · nlinarith [mul_le_mul_of_nonneg_left d.2 (hm i),hm i]
  exact (not_lt.mpr ((bound h le_rfl).trans (mul_le_mul_of_nonneg_right hθ (hm 0)))) hb

end Dropout

#print axioms Dropout.swap_rank
#print axioms Dropout.swap_monotone
#print axioms Dropout.one_rank
#print axioms Dropout.all_ranks
#print axioms Dropout.midpoint_swap
#print axioms Dropout.split_fraction
#print axioms Dropout.concentration_path
