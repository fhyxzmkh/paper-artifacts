import Paper.LatticePackedConvolution

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {N : ℕ} [NeZero N]

theorem cyclicConvolution_assoc {R : Type*} [Semiring R] (a b c : ZMod N → R) :
    cyclicConvolution (cyclicConvolution a b) c = cyclicConvolution a (cyclicConvolution b c) := by
  ext i
  simp only [cyclicConvolution, Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun k => ?_
  change (a j * b (k-j)) * c (i-k) = a j * (b (k-j) * c (i-j-(k-j)))
  rw [show i-j-(k-j) = i-k by ring, mul_assoc]

def cyclicPointMass {R : Type*} [Semiring R] (i : ZMod N) : R :=
  if i = 0 then 1 else 0

theorem cyclicConvolution_pointMass {R : Type*} [Semiring R] (a : ZMod N → R) :
    cyclicConvolution cyclicPointMass a = a := by
  ext i
  simp [cyclicConvolution, cyclicPointMass, ite_mul]

def cyclicConvolutionPower {R : Type*} [Semiring R] (a : ZMod N → R) : ℕ → ZMod N → R
  | 0 => cyclicPointMass
  | n+1 => cyclicConvolution (cyclicConvolutionPower a n) a

theorem cyclicConvolutionPower_add {R : Type*} [Semiring R] (a : ZMod N → R) (n m : ℕ) :
    cyclicConvolutionPower a (n+m) =
      cyclicConvolution (cyclicConvolutionPower a n) (cyclicConvolutionPower a m) := by
  induction m with
  | zero =>
    ext i
    simp [cyclicConvolutionPower, cyclicConvolution, cyclicPointMass, mul_ite, sub_eq_zero]
  | succ m ih =>
    rw [Nat.add_succ, cyclicConvolutionPower, ih, cyclicConvolution_assoc, cyclicConvolutionPower]

theorem cyclicConvolutionPower_mass {R : Type*} [Semiring R] (a : ZMod N → R)
    (h : ∑ i, a i = 1) (n : ℕ) : ∑ i, cyclicConvolutionPower a n i = 1 := by
  induction n with
  | zero => simp [cyclicConvolutionPower, cyclicPointMass]
  | succ n ih => simp only [cyclicConvolutionPower, sum_cyclicConvolution, ih, h, mul_one]

end Paper

