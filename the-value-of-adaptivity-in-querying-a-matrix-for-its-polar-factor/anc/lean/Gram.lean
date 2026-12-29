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
/- Work in a commutative ring of random variables with finite moments.
An additive expectation suffices. V need only be closed under + and -.
The Gaussian input is the univariate fourth moment on V, not Wick's formula. -/
variable {A : Type*} [CommRing A] (E : A →+ ℝ)
variable (V : A → Prop)
  (addV : ∀ x y, V x → V y → V (x+y))
  (subV : ∀ x y, V x → V y → V (x-y))
  (four : ∀ x, V x → E (x^4) = 3 * E (x^2)^2)

lemma exp_plus_sq (x y : A) :
    E ((x+y)^2) = E (x^2) + 2*E (x*y) + E (y^2) := by
  rw [show (x+y)^2 = x^2 + (x*y+x*y) + y^2 by ring]
  simp only [map_add]
  ring

lemma exp_minus_sq (x y : A) :
    E ((x-y)^2) = E (x^2) - 2*E (x*y) + E (y^2) := by
  rw [show (x-y)^2 = x^2 - (x*y+x*y) + y^2 by ring]
  simp only [map_add, map_sub]
  ring

include addV subV four in
theorem pair_squares (x y : A) (hx : V x) (hy : V y) :
    E ((x*y)^2) = E (x^2)*E (y^2) + 2*E (x*y)^2 := by
  have id : (x+y)^4 + (x-y)^4 = 2 • x^4 + 2 • y^4 + 12 • (x*y)^2 := by
    simp only [nsmul_eq_mul]
    ring
  have h := congrArg E id
  simp only [map_add, map_nsmul] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [four _ (addV x y hx hy), four _ (subV x y hx hy), four x hx, four y hy,
    exp_plus_sq, exp_minus_sq] at h
  linarith only [h]

include addV subV four in
theorem one_pair (x y z : A) (hx : V x) (hy : V y) (hz : V z) :
    E ((x*y)*(x*z)) = E (x^2)*E (y*z) + 2*E (x*y)*E (x*z) := by
  have h := pair_squares E V addV subV four x (y+z) hx (addV _ _ hy hz)
  rw [mul_add, exp_plus_sq, exp_plus_sq, map_add,
      pair_squares E V addV subV four x y hx hy,
      pair_squares E V addV subV four x z hx hz] at h
  linarith only [h]

include addV subV four in
theorem wick_four (x y z w : A) (hx : V x) (hy : V y) (hz : V z) (hw : V w) :
    E ((x*y)*(z*w)) =
      E (x*z)*E (y*w) + E (x*y)*E (z*w) + E (z*y)*E (x*w) := by
  have h := one_pair E V addV subV four (x+z) y w (addV _ _ hx hz) hy hw
  rw [show ((x+z)*y)*((x+z)*w) =
      (x*y)*(x*w) + (z*y)*(z*w) + ((x*y)*(z*w) + (x*y)*(z*w)) by ring,
      exp_plus_sq] at h
  simp only [add_mul, map_add] at h
  have h₁ := one_pair E V addV subV four x y w hx hy hw
  have h₂ := one_pair E V addV subV four z y w hz hy hw
  linarith only [h,h₁,h₂]

variable {I : Type*} [Fintype I]

/-- The centered Gram fluctuation. Entrywise products of expectations
are subtracted outside the random-variable algebra. -/
def gramVar (T : I → I → A) : ℝ :=
  ∑ a, ∑ b, (E ((∑ i, T i a * T i b)^2) - E (∑ i, T i a * T i b)^2)

def leftGramSq (T : I → I → A) : ℝ :=
  ∑ i, ∑ j, (∑ a, E (T i a * T j a))^2

def crossTerm (T : I → I → A) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, E (T i a * T j b) * E (T i b * T j a)

def covEnergy (T : I → I → A) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, E (T i a * T j b)^2

lemma swapPairs (f : I → I → I → I → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) =
      ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := by
      apply sum_congr rfl; intro a _; rw [sum_comm]
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := by
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro a _; rw [sum_comm]
    _ = _ := by apply sum_congr rfl; intro i _; rw [sum_comm]

include addV subV four in
theorem wick_gram (T : I → I → A) (ht : ∀ i a, V (T i a)) :
    gramVar E T = leftGramSq E T + crossTerm E T := by
  have single (a b : I) :
      E ((∑ i, T i a * T i b)^2) - E (∑ i, T i a * T i b)^2 =
      ∑ i, ∑ j, (E (T i a * T j a) * E (T i b * T j b) +
        E (T i a * T j b) * E (T i b * T j a)) := by
    simp only [sq, sum_mul, mul_sum, map_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [mul_comm (T j a * T j b) (T i a * T i b), wick_four E V addV subV four _ _ _ _ (ht i a) (ht i b) (ht j a) (ht j b),
        mul_comm (T j a) (T i b)]
    ring
  unfold gramVar
  simp_rw [single]
  rw [swapPairs]
  simp only [leftGramSq, crossTerm, sq, sum_mul, mul_sum, sum_add_distrib]
  congr 1
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _; exact mul_comm _ _

theorem cross_bound (T : I → I → A) : -covEnergy E T ≤ crossTerm E T := by
  unfold covEnergy crossTerm
  simp only [← sum_neg_distrib]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  let f := fun a b => E (T i a * T j b)
  change (∑ a, ∑ b, -(f a b)^2) ≤ ∑ a, ∑ b, f a b * f b a
  have ha : 0 ≤ ∑ a, ∑ b, (f a b + f b a)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum] at ha
  have hswap : (∑ a, ∑ b, (f b a)^2) = ∑ a, ∑ b, (f a b)^2 := sum_comm
  rw [hswap] at ha
  simp only [sum_neg_distrib]
  linarith only [ha]

include addV subV four in
theorem gram_lower (T : I → I → A) (ht : ∀ i a, V (T i a)) :
    leftGramSq E T - covEnergy E T ≤ gramVar E T := by
  rw [wick_gram E V addV subV four T ht]
  linarith only [cross_bound E T]

end
end Polar

#print axioms Polar.exp_plus_sq
#print axioms Polar.exp_minus_sq
#print axioms Polar.pair_squares
#print axioms Polar.one_pair
#print axioms Polar.wick_four
#print axioms Polar.swapPairs
#print axioms Polar.wick_gram
#print axioms Polar.cross_bound
#print axioms Polar.gram_lower
