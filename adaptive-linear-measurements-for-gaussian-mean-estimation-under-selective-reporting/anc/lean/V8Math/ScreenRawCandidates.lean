import V8Math.ScreenReportExtraction
import V8Math.ScreenOpeningLaw
import V8Math.ScreenScanOutput

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

private theorem order_eligible {n : ℕ} (eligible : Fin n → Bool) (key : Reports n)
    (hBefore : ∀ {i j}, eligible i = true → eligible j = false → key i < key j)
    (i : Fin n) (hi : i.val < slotCount eligible) :
    eligible (Tuple.sort key i) = true := by
  by_contra h
  have h' : eligible (Tuple.sort key i) = false := Bool.eq_false_of_not_eq_true h
  have hCt : slotCount eligible ≤ Ranks.below key (key (Tuple.sort key i)) := by
    unfold slotCount
    rw [Fintype.card_subtype,Finset.card_filter,Ranks.below]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : eligible j = true
    · simp [hj,hBefore hj h']
    · simp only [ite_eq_right hj,Nat.zero_le]
  exact (lt_irrefl (key (Tuple.sort key i))) ((Ranks.order_lt i key _).mpr (hi.trans_le hCt))

theorem order_eq_of_eligible {n : ℕ} (eligible : Fin n → Bool) (a b : Reports n)
    (ha : ∀ {i j}, eligible i = true → eligible j = false → a i < a j)
    (hb : ∀ {i j}, eligible i = true → eligible j = false → b i < b j)
    (hEq : ∀ i, eligible i = true → a i = b i) (i : Fin n) (hi : i.val < slotCount eligible) :
    Ranks.order i a = Ranks.order i b := by
  have h₁ := order_eligible eligible a @ha i hi
  have h₂ := order_eligible eligible b @hb i hi
  have hBelow (j : Fin n) (hj : eligible j = true) :
      Ranks.below a (a j) = Ranks.below b (b j) := by
    unfold Ranks.below
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : eligible q = true
    · rw [hEq q hq,hEq j hj]
    · have hq' := Bool.eq_false_of_not_eq_true hq
      simp only [ite_eq_right (le_of_lt (ha hj hq')).not_gt,ite_eq_right (le_of_lt (hb hj hq')).not_gt]
  apply le_antisymm
  · by_contra! h
    have h' : Ranks.order i b < b (Tuple.sort a i) := by
      rw [← hEq (Tuple.sort a i) h₁]
      exact h
    have ht := (Ranks.order_lt i b _).mp h'
    rw [← hBelow _ h₁] at ht
    exact (lt_irrefl _) ((Ranks.order_lt i a _).mpr ht)
  · by_contra! h
    have h' : Ranks.order i a < a (Tuple.sort b i) := by
      rw [hEq (Tuple.sort b i) h₂]
      exact h
    have ht := (Ranks.order_lt i a _).mp h'
    rw [hBelow _ h₂] at ht
    exact (lt_irrefl _) ((Ranks.order_lt i b _).mpr ht)

variable {N m : ℕ} (c : ScreenReadPlan N m)

def rawEligible (z : Fin c.pairs → ℝ × ℝ) (i : Fin c.pairs) : Bool :=
  decide (c.threshold < |(z i).1-(z i).2|)

def rawSideKey (upper : Bool) (z : Fin c.pairs → ℝ × ℝ) (i : Fin c.pairs) : ℝ :=
  if upper then -(max (z i).1 (z i).2) else min (z i).1 (z i).2

def rawSortKey (upper : Bool) (z : Fin c.pairs → ℝ × ℝ) (i : Fin c.pairs) : ℝ :=
  if c.rawEligible z i then rawSideKey c upper z i else 1+∑ j : Fin c.pairs, |rawSideKey c upper z j|

theorem rawSortKey_eligible_lt (upper : Bool) (z : Fin c.pairs → ℝ × ℝ) {i j : Fin c.pairs}
    (hi : c.rawEligible z i = true) (hj : c.rawEligible z j = false) :
    c.rawSortKey upper z i < c.rawSortKey upper z j := by
  unfold rawSortKey
  simp only [hi,hj,ite_true,Bool.false_eq_true,ite_false]
  have ha := le_abs_self (rawSideKey c upper z i)
  have hs : |rawSideKey c upper z i| ≤ ∑ j : Fin c.pairs, |rawSideKey c upper z j| :=
    Finset.single_le_sum (f := fun j : Fin c.pairs => |rawSideKey c upper z j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  linarith only [ha,hs]

def rawCandidate (upper : Bool) (z : Fin c.pairs → ℝ × ℝ) (i : ℕ) : ℝ :=
  if hi : i < c.pairs then
    if upper then -(Ranks.order ⟨i,hi⟩ (c.rawSortKey upper z))
    else Ranks.order ⟨i,hi⟩ (c.rawSortKey upper z)
  else 0

theorem record_candidate_eq_raw {S : Type} [MeasurableSpace S]
    (w : S × Reports N) (upper : Bool) {j : ℕ} (hj : j < c.openingCount (c.record w))
    (h : c.retained ≤ c.openingCount (c.record w) ∧ c.openingCount (c.record w) ≤ m-c.pairs) :
    c.candidate upper j (c.record w) = c.rawCandidate upper (c.pairReports w.2) j := by
  have hJ : j < c.pairs := hj.trans_le (slotCount_le (c.qualified (c.record w)))
  have hE : c.rawEligible (c.pairReports w.2) = c.qualified (c.record w) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [c.record_qualified_eq_openingBit]
    by_cases hBit : c.threshold < |(c.pairReports w.2 i).1-(c.pairReports w.2 i).2| <;>
      simp [rawEligible,openingBit,hBit]
  have hO := order_eq_of_eligible (c.qualified (c.record w))
    (c.sortKey upper (c.record w)) (c.rawSortKey upper (c.pairReports w.2))
    (fun hi hj => c.sortKey_qualified_lt upper (c.record w) hi hj)
    (fun hi hj => c.rawSortKey_eligible_lt upper (c.pairReports w.2) (by rwa [hE]) (by rwa [hE]))
    (fun i hi => by
      have hP := c.record_qualified_reads w i h hi
      simp only [sortKey,rawSortKey,hE,hi,ite_true,sideKey,rawSideKey,hP.1,hP.2,pairReports])
    ⟨j,hJ⟩ hj
  simp only [candidate,rawCandidate,dite_eq_left hJ,hO]

end
end V8.RealModel.ScreenReadPlan