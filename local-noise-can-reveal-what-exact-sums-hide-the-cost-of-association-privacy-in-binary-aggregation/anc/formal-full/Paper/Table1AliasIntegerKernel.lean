import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

set_option autoImplicit false

namespace Paper.Table1AliasInteger

/-- The upper-threshold likelihood normalizer in integer units. -/
def thresholdDenominator (T cutoff ln ld ud : ℕ) : ℕ :=
  let high := (List.range (T+1)).foldl
    (fun acc i => if cutoff ≤ i then acc + Nat.fast_choose T i else acc) 0
  ud * ((2^T-high)*ld+high*ln)

/-- The common-denominator upper likelihood at a two-block count. -/
def thresholdNumerator (a b cutoff ld un ud i j : ℕ) : ℕ :=
  Nat.fast_choose a i * Nat.fast_choose b j * ld *
    (if cutoff ≤ i+j then un else ud)

/-- Integer row mass under the rational repaired density. -/
def pairNumerator (T a b : ℕ) (densityNumerator : ℕ → ℕ) (i j : ℕ) : ℕ :=
  Nat.fast_choose a i * Nat.fast_choose b j * densityNumerator (T-(i+j))

/-- Moment numerator computed after marginalizing one block. -/
def firstMoment (a b : ℕ) (C : ℕ → ℕ → ℕ) (A B : ℕ) : ℕ :=
  ∑ i : Fin (a+1), (∑ j : Fin (b+1), C i.val j.val) * (A^i.val * B^(a-i.val))

def secondMoment (a b : ℕ) (C : ℕ → ℕ → ℕ) (A B : ℕ) : ℕ :=
  ∑ j : Fin (b+1), (∑ i : Fin (a+1), C i.val j.val) * (A^j.val * B^(b-j.val))

end Paper.Table1AliasInteger