import V8Math.ScreenScanDecode

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace V8.RealModel
noncomputable section
namespace ScreenReadPlan

variable {N m : ℕ} (c : ScreenReadPlan N m) {S : Type} [MeasurableSpace S]

theorem record_two_not_stopped (w : S × Reports N) :
    ((c.program S).replay 2 (w.1,c.record w)).stopped = false := by
  let p := c.program S
  let z := (w.1,c.record w)
  let u := p.replay 1 z
  let a := c.secondMask z.2
  let q := p.proposal 1 z.1 z.2 u
  have h₁ : u =
      (c.pairs,BatchReplay.appendRows 0 c.pairs 0 c.firstRows,fun _ => false,false) := c.record_first_state w
  have hs : u.stopped = false := by rw [h₁]
  have hu : u.used=c.pairs := by rw [h₁]
  have hq : q = BatchReplay.packedProposal m a c.secondRows a := by
    unfold q BatchReplay.Program.proposal p program
    simp only [Nat.one_ne_zero,ite_false]
    rw [hu,c.primeMask_prefix]
  have hfit : u.used+q.count ≤ m := by
    rw [hu,hq]
    exact c.secondMask_fits z.2
  have h := p.advance_accept 1 z.1 z.2 u hs hfit
  change (p.advance 1 z.1 z.2 u).stopped = false
  rw [h]

theorem record_prefix_final (w : S × Reports N) :
    let u := (c.program S).replay 2 (w.1,c.record w)
    BatchReplay.prefixAnswers u.used (c.record w) = c.record w := by
  intro u
  funext i
  by_cases hi : i.val < u.used
  · simp only [BatchReplay.prefixAnswers,ite_eq_left hi]
  · rw [BatchReplay.prefixAnswers,ite_eq_right hi,record,LinearPolicy.record_eq]
    have hu := (c.program S).replay_unused (w.1,c.record w) 2 i (le_of_not_gt hi)
    change 0 = rowRead (((c.program S).replay 2 (w.1,c.record w)).rows i) w.2
    simp [hu,rowRead]

theorem screenedStrategy_output (α : ℝ) (w : c.screenSeed.space × Reports N) :
    (c.screenedStrategy α).output w =
      clipLocation (c.scanReadout α (w.1,0,fun _ => false,c.record w)) := by
  have h := (c.program c.screenSeed.space).toStrategy_output_complete 2
    (c.scanReadout_meas α) w (c.record_two_not_stopped w)
  let u := (c.program c.screenSeed.space).replay 2 (w.1,c.record w)
  change (c.screenedStrategy α).output w =
    clipLocation (c.scanReadout α (w.1,u.used,u.metadata,BatchReplay.prefixAnswers u.used (c.record w))) at h
  rw [c.record_prefix_final w] at h
  exact h

theorem record_qualified (w : S × Reports N) (i : Fin c.pairs) :
    c.qualified (c.record w) i = true ↔ c.threshold < |w.2 (c.left i)-w.2 (c.right i)| := by
  change (if c.threshold < |c.diffs (c.record w) i| then true else false) = true ↔ _
  rw [c.record_diff w i]
  split <;> simp_all

theorem record_qualified_reads (w : S × Reports N) (i : Fin c.pairs)
    (h : c.retained ≤ c.openingCount (c.record w) ∧ c.openingCount (c.record w) ≤ m-c.pairs)
    (hi : c.qualified (c.record w) i = true) :
    c.leftValue (c.record w) i = w.2 (c.left i) ∧
      c.rightValue (c.record w) i = w.2 (c.right i) := by
  have hmask : c.secondMask (c.record w) (Fin.castAdd (28*(c.correctionSize-1)) i) = true := by
    have h' : c.retained ≤ slotCount (c.qualified (c.record w)) ∧
        slotCount (c.qualified (c.record w)) ≤ m-c.pairs := h
    simp only [secondMask,secondMaskFromQualification,h',and_self,ite_true,Fin.addCases_left,hi]
  exact ⟨c.record_left_recovered w i hmask,c.record_right_recovered w i hmask⟩

theorem candidate_uses_qualified (upper : Bool) (y : BatchReplay.Answers m)
    {j : ℕ} (hj : j < c.openingCount y) :
    ∃ h : j < c.pairs, c.qualified y (Tuple.sort (c.sortKey upper y) (⟨j,h⟩ : Fin c.pairs)) = true := by
  have hjp : j < c.pairs := hj.trans_le (slotCount_le (c.qualified y))
  refine ⟨hjp,?_⟩
  let i := Tuple.sort (c.sortKey upper y) (⟨j,hjp⟩ : Fin c.pairs)
  by_contra! hi
  have hif : c.qualified y i = false := Bool.eq_false_of_not_eq_true hi
  have hCount : c.openingCount y ≤ Ranks.below (c.sortKey upper y) (c.sortKey upper y i) := by
    unfold openingCount slotCount
    rw [Fintype.card_subtype,Finset.card_filter,Ranks.below]
    apply Finset.sum_le_sum
    intro q _
    by_cases hq : c.qualified y q = true
    · simp [hq,c.sortKey_qualified_lt upper y hq hif]
    · simp only [ite_eq_right hq,Nat.zero_le]
  exact (lt_irrefl (c.sortKey upper y i)) ((Ranks.order_lt ⟨j,hjp⟩ (c.sortKey upper y)
    (c.sortKey upper y i)).mpr (hj.trans_le hCount))

end ScreenReadPlan
end
end V8.RealModel