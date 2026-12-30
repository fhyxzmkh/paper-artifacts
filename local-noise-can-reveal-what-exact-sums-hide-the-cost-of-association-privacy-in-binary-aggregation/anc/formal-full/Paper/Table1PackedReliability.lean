import Paper.Table1PackedCrt
import Paper.Table1CyclicBridge
import Paper.LatticePackedPower

set_option autoImplicit false

namespace Paper

open scoped BigOperators

def table1PackedPoint (P : ℕ) {a b : ℕ} (reversed : Bool) (z : Table1BlockCounts a b) :
    ZMod (P*(P+1)) :=
  let q : ZMod (P*(P+1)) := (P+1)*z.1.val+P*z.2.val
  if reversed then -q else q

theorem table1PackedRow_eq_pack (P w a b : ℕ) [NeZero P]
    (c : ℕ → ℕ → ℕ) (reversed : Bool) :
    packedBlockRow P (P+1) w a b c reversed =
      packCyclicDigits (2^w) (cyclicPushforward (table1PackedPoint P (a := a) (b := b) reversed)
        (fun z => c z.1.val z.2.val)) := by
  rw [packedBlockRow_eq_sum, packCyclicDigits_pushforward, Fintype.sum_prod_type]
  simp only [packedBlockIndex_adjacent, table1PackedPoint]

theorem table1CyclicRowWeight_eq_pushforward (P : ℕ) {a b : ℕ} (reversed : Bool)
    (p : Table1BlockCounts a b → ℝ) (i : ZMod (P*(P+1))) :
    table1CyclicRowWeight (adjacentBlockEquiv P) p (if reversed then -i else i) =
      cyclicPushforward (table1PackedPoint P reversed) p i := by
  simp only [table1CyclicRowWeight, table1PeriodicRowWeight, cyclicPushforward]
  refine Finset.sum_congr rfl fun z _ => ?_
  have henc := adjacentBlockEquiv_encode P z.1.val z.2.val
  have h : table1RowResidue P (P+1) z = adjacentBlockEquiv P (if reversed then -i else i) ↔
      table1PackedPoint P reversed z = i := by
    unfold table1RowResidue
    rw [← henc, (adjacentBlockEquiv P).injective.eq_iff]
    cases reversed
    · simp [table1PackedPoint]
    · change ((↑P+1)*z.1.val+↑P*z.2.val : ZMod (P*(P+1))) = -i ↔
        -((↑P+1)*z.1.val+↑P*z.2.val : ZMod (P*(P+1))) = i
      exact neg_eq_iff_eq_neg.symm
  simp only [h]

theorem cyclicPushforward_sum {N : ℕ} {α : Type*} [Fintype α]
    (encode : α → ZMod N) (p : α → ℝ) [NeZero N] :
    ∑ i, cyclicPushforward encode p i = ∑ j, p j := by
  simp only [cyclicPushforward]
  rw [Finset.sum_comm]
  simp


theorem table1PackedPower_lower (P p l n a b : ℕ) [NeZero P] (hl : 0 < l)
    (hMul : (2^p)^2 < 2^(p+l)-1) (hMask : P*(P+1)*(2^l-1) < 2^(p+l)-1)
    (weight : Table1BlockCounts a b → ℝ) (hMass : ∑ i, weight i = 1)
    (c : ℕ → ℕ → ℕ) (hc : ∀ z : Table1BlockCounts a b,
      (c z.1.val z.2.val : ℝ)/(2 : ℝ)^p ≤ weight z) :
    PackedLowerMass (2^p) (2^(p+l))
      (packedTable1Power P (P+1) p l n
        (packedBlockRow P (P+1) (p+l) a b c false)
        (packedBlockRow P (P+1) (p+l) a b c true))
      (cyclicConvolutionPower (table1CyclicPairWeight (adjacentBlockEquiv P) weight) (n/2)) := by
  let e := adjacentBlockEquiv P
  let ρ := table1CyclicRowWeight e weight
  have hRow (rev : Bool) : PackedLowerMass (2^p) (2^(p+l))
      (packedBlockRow P (P+1) (p+l) a b c rev) (fun i => ρ (if rev then -i else i)) := by
    refine ⟨cyclicPushforward (table1PackedPoint P rev) (fun z : Table1BlockCounts a b => c z.1.val z.2.val),
      table1PackedRow_eq_pack P (p+l) a b c rev, fun i => ?_⟩
    change _ ≤ ρ (if rev then -i else i)
    rw [show ρ (if rev then -i else i) = _ from table1CyclicRowWeight_eq_pushforward P rev weight i]
    exact cyclicPushforward_cast_le _ (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc) i
  have hMassρ (rev : Bool) : ∑ i, ρ (if rev then -i else i) = 1 := by
    simp only [ρ, e, table1CyclicRowWeight_eq_pushforward, cyclicPushforward_sum, hMass]
  have hPair := PackedLowerMass.primitive hl hMul hMask (hMassρ false) (hMassρ true) (hRow false) (hRow true)
  have hMassPair : ∑ i, table1CyclicPairWeight e weight i = 1 := by
    unfold table1CyclicPairWeight
    rw [sum_cyclicConvolution]
    have hF : ∑ i, ρ i = 1 := hMassρ false
    have hT : ∑ i, ρ (-i) = 1 := hMassρ true
    change (∑ i, ρ i)*(∑ i, ρ (-i)) = 1
    rw [hF,hT,mul_one]
  have hp : cyclicConvolutionPower (table1CyclicPairWeight e weight) 1 =
      table1CyclicPairWeight e weight := by simp [cyclicConvolutionPower, cyclicConvolution_pointMass]
  have hb : PackedLowerMass (2^p) (2^(p+l)) (2^p)
      (cyclicConvolutionPower (table1CyclicPairWeight e weight) 0) := PackedLowerMass.base
  unfold packedTable1Power
  have h := packedPowerLoop_lower hl hMul hMask hMassPair (n/2) _ _ 1 0 (by
    rw [hp]
    simpa only [table1CyclicPairWeight, ρ, Bool.false_eq_true, ite_false, ite_true] using hPair) hb
  simpa only [zero_add,mul_one] using h

end Paper

