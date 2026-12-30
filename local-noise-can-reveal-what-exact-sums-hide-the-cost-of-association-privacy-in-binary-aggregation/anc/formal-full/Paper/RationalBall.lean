import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Paper

open scoped BigOperators

/-- A rational center and an absolute error bound. -/
abbrev RationalBall := ℚ × ℚ

namespace RationalBall

def Covers (A : RationalBall) (x : ℝ) : Prop :=
  |x-(A.1 : ℝ)| ≤ (A.2 : ℝ)

def point (x : ℚ) : RationalBall := (x,0)

def neg (A : RationalBall) : RationalBall := (-A.1,A.2)

def sub (A B : RationalBall) : RationalBall := A+neg B

def mul (A B : RationalBall) : RationalBall :=
  (A.1*B.1,|A.1| * B.2+|B.1| * A.2+A.2*B.2)

def pow (A : RationalBall) : ℕ → RationalBall
  | 0 => point 1
  | n+1 => mul (pow A n) A

theorem covers_point (x : ℚ) : (point x).Covers (x : ℝ) := by
  simp [Covers,point]

theorem radius_nonneg {A : RationalBall} {x : ℝ} (h : A.Covers x) : 0 ≤ (A.2 : ℝ) :=
  (abs_nonneg _).trans h

theorem abs_le {A : RationalBall} {x : ℝ} (h : A.Covers x) :
    |x| ≤ (|A.1|+A.2 : ℚ) := by
  rw [Rat.cast_add,Rat.cast_abs]
  have he : x = (A.1 : ℝ)+(x-(A.1 : ℝ)) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add_right h _)

theorem of_le_radius {A : RationalBall} {x : ℝ} {r : ℚ} (h : A.Covers x) (hr : A.2 ≤ r) :
    Covers (A.1,r) x :=
  h.trans (by exact_mod_cast hr)

theorem positive {A : RationalBall} {x : ℝ} (h : A.Covers x) (hp : A.2 < A.1) : 0 < x := by
  have hl := (_root_.abs_le.mp (show |x-(A.1 : ℝ)| ≤ (A.2 : ℝ) from h)).1
  have hp' : (A.2 : ℝ) < (A.1 : ℝ) := by exact_mod_cast hp
  linarith only [hl,hp']

theorem covers_add {A B : RationalBall} {x y : ℝ} (hx : A.Covers x) (hy : B.Covers y) :
    (A+B).Covers (x+y) := by
  change |x+y-((A.1+B.1 : ℚ) : ℝ)| ≤ ((A.2+B.2 : ℚ) : ℝ)
  push_cast
  rw [show x+y-((A.1 : ℝ)+(B.1 : ℝ)) = (x-(A.1 : ℝ))+(y-(B.1 : ℝ)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem covers_neg {A : RationalBall} {x : ℝ} (h : A.Covers x) : A.neg.Covers (-x) := by
  unfold Covers neg
  push_cast
  rw [show -x - -(A.1 : ℝ) = -(x-(A.1 : ℝ)) by ring,abs_neg]
  exact h

theorem covers_sub {A B : RationalBall} {x y : ℝ} (hx : A.Covers x) (hy : B.Covers y) :
    (A.sub B).Covers (x-y) := by
  simpa only [sub,sub_eq_add_neg] using covers_add hx (covers_neg hy)

theorem covers_mul {A B : RationalBall} {x y : ℝ} (hx : A.Covers x) (hy : B.Covers y) :
    (A.mul B).Covers (x*y) := by
  let u : ℝ := x-(A.1 : ℝ)
  let v : ℝ := y-(B.1 : ℝ)
  have hEq : x*y-(A.1 : ℝ)*(B.1 : ℝ) = (A.1 : ℝ)*v+(B.1 : ℝ)*u+u*v := by
    dsimp [u,v]
    ring
  unfold Covers mul
  push_cast
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (radius_nonneg hx)

theorem covers_pow {A : RationalBall} {x : ℝ} (h : A.Covers x) (n : ℕ) :
    (A.pow n).Covers (x^n) := by
  induction n with
  | zero => simpa only [pow,pow_zero,Rat.cast_one] using covers_point 1
  | succ n ih =>
    rw [pow,pow_succ]
    exact covers_mul ih h

theorem covers_sum {ι : Type*} (s : Finset ι) (A : ι → RationalBall) (f : ι → ℝ)
    (h : ∀ i ∈ s, (A i).Covers (f i)) :
    (∑ i ∈ s, A i).Covers (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Covers]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact covers_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end RationalBall

end Paper

