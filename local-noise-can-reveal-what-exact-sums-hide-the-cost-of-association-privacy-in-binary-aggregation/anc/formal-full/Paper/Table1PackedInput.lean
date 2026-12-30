import Paper.LatticePackedKernel
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Paper

structure Table1ThresholdWeights where
  dimension : ℕ
  cutoffCount : ℕ
  ratioLowerNumerator : ℕ
  ratioLowerDenominator : ℕ
  ratioUpperNumerator : ℕ
  ratioUpperDenominator : ℕ

def Table1ThresholdWeights.highCount (d : Table1ThresholdWeights) : ℕ :=
  (List.range (d.dimension+1)).foldl (fun acc i =>
    if d.cutoffCount ≤ i then acc + Nat.fast_choose d.dimension i else acc) 0

def Table1ThresholdWeights.lowerWord (d : Table1ThresholdWeights) (p a b x y : ℕ) : ℕ :=
  let high := d.highCount
  let low := 2^d.dimension - high
  let denom := low*d.ratioUpperDenominator+high*d.ratioUpperNumerator
  let c := (2^p)*(Nat.fast_choose a x)*(Nat.fast_choose b y)*d.ratioUpperDenominator
  if d.cutoffCount ≤ x+y then
    (c*d.ratioLowerNumerator)/(denom*d.ratioLowerDenominator)
  else c/denom

def packedTable1Power (P Q p l n row reversed : ℕ) : ℕ :=
  let pair := packedRoundedMultiply (P*Q) p l row reversed
  packedPowerLoop (P*Q) p l pair (2^p) (n/2)

end Paper

