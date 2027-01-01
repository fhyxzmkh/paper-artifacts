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


/-- Independent marks, encoded by their expected multiplicative sign.
    False means a matching position and true means a mismatch. -/
def mask (p : ℝ) : List Bool → ℝ
  | [] => 1
  | b::bs => (1-p)*mask p bs + p*(if b then -mask p bs else mask p bs)

theorem mask_product (p : ℝ) (bs : List Bool) :
    mask p bs = (1-2*p)^(bs.count true) := by
  induction bs with
  | nil => simp [mask]
  | cons b bs ih =>
    cases b <;> simp [mask, ih, pow_succ] <;> ring

/-- a and b are d(t) and d(t−σ). The singled-out mark is averaged
    explicitly, and bs contains the mismatch indicators of all other clients. -/
theorem parity_term {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (a b : ℝ) (e : Bool) (bs : List Bool) :
    ((1-p)*((a+b)/(2*(1-p))) + p*(if e then -((a-b)/(2*p)) else (a-b)/(2*p))) *
       mask p bs = (if e then b else a)*(1-2*p)^(bs.count true) := by
  have hh : 0 < 1-p := by linarith
  rw [mask_product]
  congr 1
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring

theorem leave_one (E : Finset ℕ) (q : ℕ) (N F : ℝ) :
    ∑ i ∈ E, ((((E.card:ℝ)*(if i = q then 1 else 0)) -
      (if q ∈ E then 1 else 0))/N)*F = 0 := by
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← sum_mul, sum_sub_distrib, ← mul_sum, sum_ite_eq', sum_const, nsmul_eq_mul]
  simp

theorem flipped (mismatch : Bool) (v : ℝ) :
    2*(if mismatch then 1 else 0)*v = v - (if mismatch then -v else v) := by
  cases mismatch <;> simp
  ring

theorem mix_widths (W : Finset ℕ) (prob pred actual : ℕ → ℝ)
    (K : ℝ) (hp : ∀ w ∈ W, 0 < prob w) :
    K - (∑ w ∈ W, pred w) + (∑ w ∈ W, prob w * ((pred w-actual w)/prob w)) =
    K - ∑ w ∈ W, actual w := by
  have hw : ∀ w ∈ W, prob w * ((pred w-actual w)/prob w) = pred w-actual w := by
    intro w h
    have h' := hp w h
    field_simp
  rw [sum_congr rfl hw, sum_sub_distrib]
  ring

/-- Second moments of iid marks, with the diagonal term made explicit. -/
def pairMoment (p : ℝ) (a b : ℕ) := p^2 + (if a = b then p*(1-p) else 0)

theorem endpoint_cov (E : Finset ℕ) (s j first : ℕ)
    (hj : j ∈ E) (hf : first ∈ E) (hd : s ≠ first) (p : ℝ) :
    (pairMoment p s j - pairMoment p s first) -
      (∑ i ∈ E, (pairMoment p i j - pairMoment p i first)) / E.card =
      (if s = j then p*(1-p) else 0) := by
  unfold pairMoment
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', hj, hf, hd, ↓reduceIte]
  ring

end Dropout

#print axioms Dropout.mask_product
#print axioms Dropout.parity_term
#print axioms Dropout.leave_one
#print axioms Dropout.flipped
#print axioms Dropout.mix_widths
#print axioms Dropout.endpoint_cov
