import V8Math.TreeReplayChronology

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

private theorem actualState_reject (w : c.actualInput) (j : ℕ)
    (hs : (c.actualState j w).stopped = false)
    (hf : c.budget < (c.actualState j w).used+
      (c.program.proposal j w.1 (c.actualAnswers w) (c.actualState j w)).count) :
    let u := c.actualState j w
    c.actualState (j+1) w = (u.used,u.rows,u.metadata,true) :=
  c.program.advance_reject j w.1 (c.actualAnswers w) (c.actualState j w) hs hf

/-- Each occupied metadata cell points into the actual query prefix and carries its row answer. -/
theorem actualState_node (w : c.actualInput) {j : ℕ} (hj : j ≤ c.feedback+1)
    (i : Fin c.labelCount) :
    let u := c.actualState j w
    let m := u.metadata i
    m = (c.budget,0) ∨
      (m.1 < u.used ∧ c.answerAt m.1 (c.actualAnswers w) = rowRead (c.laterRows i) w.2) := by
  induction j with
  | zero =>
    exact Or.inl rfl
  | succ j ih =>
    by_cases h0 : j = 0
    · subst j
      rw [c.actual_first]
      let l := c.labelIndex.symm i
      by_cases hl : l.1.val = 0
      · let b : Fin c.blocks := l.2.1
        have hmeta : c.firstMetadata i = (1+b.val,1) := by
          unfold firstMetadata
          rw [ite_eq_left (show (c.labelIndex.symm i).1.val = 0 from hl)]
        have hrow : c.laterRows i = c.rootRow b := by
          unfold laterRows rootRow
          change treeForestRow c.completeEmbedding l.2 = treeForestRow c.completeEmbedding (c.rootNode b)
          rcases l with ⟨j,node⟩
          have hj0 : j = 0 := Fin.ext hl
          subst j
          have hh : node = c.rootNode node.1 := by
            apply Prod.ext
            · rfl
            · apply Fin.ext
              have sz := node.2.isLt
              change node.2.val < treeLevelNodes c.t gamma c.blockPower 0 at sz
              rw [c.rootNodes_eq] at sz
              change node.2.val = 0
              omega
          exact congrArg (treeForestRow c.completeEmbedding) hh
        right
        change (c.firstMetadata i).1 < c.firstCount ∧
          c.answerAt (c.firstMetadata i).1 (c.actualAnswers w) = rowRead (c.laterRows i) w.2
        rw [hmeta,hrow]
        have hfit : 1+b.val < c.firstCount := by
          change 1+b.val < 1+c.blocks+c.remainder
          have := b.isLt
          omega
        refine ⟨hfit,?_⟩
        unfold answerAt
        rw [dite_eq_left (hfit.trans_le c.firstCount_fits)]
        exact c.actualAnswers_root w b
      · left
        change c.firstMetadata i = _
        exact ite_eq_right hl
    · have hprev := ih (Nat.le_of_succ_le hj)
      let u := c.actualState j w
      let v := c.actualPrefix j w
      let mask := c.childMask j v
      let next := c.actualState (j+1) w
      by_cases hs : u.stopped = true
      · have he : next = u := c.program.advance_frozen j w.1 (c.actualAnswers w) u hs
        change next.metadata i = (c.budget,0) ∨
          ((next.metadata i).1 < next.used ∧
            c.answerAt (next.metadata i).1 (c.actualAnswers w) = rowRead (c.laterRows i) w.2)
        rw [he]
        exact hprev
      · have hs0 : u.stopped = false := Bool.eq_false_of_not_eq_true hs
        have hj0 : 0 < j := Nat.pos_of_ne_zero h0
        by_cases hf : u.used+slotCount mask ≤ c.budget
        · have he := c.actual_accept w hj0 hs0 hf
          change next.metadata i = (c.budget,0) ∨
            ((next.metadata i).1 < next.used ∧
              c.answerAt (next.metadata i).1 (c.actualAnswers w) = rowRead (c.laterRows i) w.2)
          rw [show next = _ from he]
          by_cases hi : mask i = true
          · let l := c.labelIndex.symm i
            have hli : c.labelIndex l = i := c.labelIndex.apply_symm_apply i
            have hlevel := c.childMask_level j v i hi
            have hslot : (c.childMetadata j v i).1 = u.used+(slotPerm mask i).val := by
              have hselected := c.childMetadata_selected j v l (by rw [hli]; exact hi) hlevel.2
              exact congrArg Prod.fst (by simpa only [hli] using hselected)
            right
            change (c.childMetadata j v i).1 < u.used+slotCount mask ∧
              c.answerAt (c.childMetadata j v i).1 (c.actualAnswers w) = rowRead (c.laterRows i) w.2
            rw [hslot]
            exact ⟨Nat.add_lt_add_left ((slotPerm_lt mask i).2 hi) _,
              c.actualAnswers_selected_child w hj0 (Nat.le_of_succ_le_succ hj) hs0 hf i hi⟩
          · have hu := c.childMetadata_unselected j v i hi
            change c.childMetadata j v i = (c.budget,0) ∨
              ((c.childMetadata j v i).1 < u.used+slotCount mask ∧
                c.answerAt (c.childMetadata j v i).1 (c.actualAnswers w) = rowRead (c.laterRows i) w.2)
            rw [hu]
            rcases hprev with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h.1.trans_le (Nat.le_add_right _ _),h.2⟩
        · have hb : c.budget < u.used+
              (c.program.proposal j w.1 (c.actualAnswers w) u).count := by
            rw [c.actual_proposal w hj0]
            exact lt_of_not_ge hf
          have he := c.actualState_reject w j hs0 hb
          change next.metadata i = (c.budget,0) ∨
            ((next.metadata i).1 < next.used ∧
              c.answerAt (next.metadata i).1 (c.actualAnswers w) = rowRead (c.laterRows i) w.2)
          rw [show next = _ from he]
          exact hprev

theorem actualPrefix_node (w : c.actualInput) {j : ℕ} (hj : j ≤ c.feedback+1)
    (i : Fin c.labelCount) (hi : ((c.actualState j w).metadata i).1 < c.budget) :
    c.answerAt ((c.actualPrefix j w).2.2.1 i).1 (c.actualPrefix j w).2.2.2 =
      rowRead (c.laterRows i) w.2 := by
  rcases c.actualState_node w hj i with h | ⟨hused,hans⟩
  · rw [h] at hi
    exact (Nat.lt_irrefl _ hi).elim
  · change c.answerAt ((c.actualState j w).metadata i).1
      (BatchReplay.prefixAnswers (c.actualState j w).used (c.actualAnswers w)) = _
    unfold answerAt at hans ⊢
    rw [dite_eq_left hi] at hans ⊢
    rw [BatchReplay.prefixAnswers,ite_eq_left hused,hans]

theorem actualPrefix_nodeDeviation (w : c.actualInput) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ c.feedback+1) (d : ℕ) (i : Fin c.labelCount)
    (hi : ((c.actualState j w).metadata i).1 < c.budget) :
    c.nodeDeviation d (c.actualPrefix j w) i =
      |rowRead (c.laterRows i) w.2 - c.nodeSize d*
        ((∑ x : Fin c.pilotCount, w.2 (Fin.natAdd c.searchCount x))/c.pilotCount)| := by
  rw [nodeDeviation,c.actualPrefix_node w hj' i hi,c.actualPrefix_pilotMean w hj]

theorem actualState_metadata_other (w : c.actualInput) {j : ℕ} (hj : 0 < j)
    (i : Fin c.labelCount) (hi : (c.labelIndex.symm i).1.val ≠ j) :
    (c.actualState (j+1) w).metadata i = (c.actualState j w).metadata i := by
  let u := c.actualState j w
  let next := c.actualState (j+1) w
  let v := c.actualPrefix j w
  let mask := c.childMask j v
  have hz : mask i ≠ true := fun h => hi (c.childMask_level j v i h).1
  by_cases hs : u.stopped = true
  · change next.metadata i = u.metadata i
    rw [show next = u from c.program.advance_frozen j w.1 (c.actualAnswers w) u hs]
  · have hs0 := Bool.eq_false_of_not_eq_true hs
    by_cases hf : u.used+slotCount mask ≤ c.budget
    · change next.metadata i = u.metadata i
      rw [show next = _ from c.actual_accept w hj hs0 hf]
      exact c.childMetadata_unselected j v i hz
    · have hb : c.budget < u.used+(c.program.proposal j w.1 (c.actualAnswers w) u).count := by
        rw [c.actual_proposal w hj]
        exact lt_of_not_ge hf
      change next.metadata i = u.metadata i
      rw [show next = _ from c.actualState_reject w j hs0 hb]

theorem actualState_metadata_future (w : c.actualInput) {j : ℕ}
    (i : Fin c.labelCount) (hi : j ≤ (c.labelIndex.symm i).1.val) :
    (c.actualState j w).metadata i = (c.budget,0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h0 : j = 0
    · subst j
      rw [c.actual_first]
      exact ite_eq_right (by omega : (c.labelIndex.symm i).1.val ≠ 0)
    · rw [c.actualState_metadata_other w (Nat.pos_of_ne_zero h0) i (by omega)]
      exact ih (Nat.le_of_succ_le hi)

theorem actualState_metadata_earlier (w : c.actualInput) {j : ℕ} (i : Fin c.labelCount)
    (hi : (c.labelIndex.symm i).1.val < j) :
    (c.actualState j w).metadata i =
      (c.actualState ((c.labelIndex.symm i).1.val+1) w).metadata i := by
  have hj := Nat.succ_le_of_lt hi
  induction j,hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [c.actualState_metadata_other w (by omega) i (by omega),ih (by omega)]

theorem actualState_open_before (w : c.actualInput) {j : ℕ}
    (h : (c.actualState (j+1) w).stopped = false) : (c.actualState j w).stopped = false := by
  by_contra hs
  have hs' : (c.actualState j w).stopped = true := Bool.eq_true_of_not_eq_false hs
  have he : c.actualState (j+1) w = c.actualState j w :=
    c.program.advance_frozen j w.1 (c.actualAnswers w) (c.actualState j w) hs'
  rw [he,hs'] at h
  contradiction

theorem actualState_open_antitone (w : c.actualInput) {j k : ℕ} (hjk : j ≤ k)
    (h : (c.actualState k w).stopped = false) :
    (c.actualState j w).stopped = false := by
  induction k,hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (c.actualState_open_before w h)

theorem actualState_open_fits (w : c.actualInput) {j : ℕ} (hj : 0 < j)
    (h : (c.actualState (j+1) w).stopped = false) :
    (c.actualState j w).used+slotCount (c.childMask j (c.actualPrefix j w)) ≤ c.budget := by
  by_contra hf
  have hq : c.budget < (c.actualState j w).used+
      (c.program.proposal j w.1 (c.actualAnswers w) (c.actualState j w)).count := by
    rw [c.actual_proposal w hj]
    exact lt_of_not_ge hf
  have he := c.actualState_reject w j (c.actualState_open_before w h) hq
  rw [he] at h
  contradiction

end TreeSearchParameters
end
end V8.RealModel

