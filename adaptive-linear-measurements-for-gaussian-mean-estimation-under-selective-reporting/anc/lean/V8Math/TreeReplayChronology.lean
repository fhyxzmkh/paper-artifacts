import V8Math.TreeReplayPlan

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

abbrev actualInput := c.seedPoint × Reports c.totalReports
abbrev replayState := BatchReplay.State (Fin c.totalReports) c.metadataType c.budget

def actualAnswers (w : c.actualInput) : BatchReplay.Answers c.budget :=
  (c.program.linearPolicy (c.feedback+1)).record w

def actualState (j : ℕ) (w : c.actualInput) : c.replayState :=
  c.program.replay j (w.1,c.actualAnswers w)

def actualPrefix (j : ℕ) (w : c.actualInput) : c.replayInput :=
  let u := c.actualState j w
  (w.1,u.used,u.metadata,BatchReplay.prefixAnswers u.used (c.actualAnswers w))

theorem actual_first (w : c.actualInput) :
    c.actualState 1 w =
      (c.firstCount,BatchReplay.appendRows 0 c.firstCount 0 c.firstRows,c.firstMetadata,false) := by
  have h := c.program.advance_accept 0 w.1 (c.actualAnswers w)
    (c.actualState 0 w) rfl (show 0+c.firstCount ≤ c.budget by simpa only [zero_add] using c.firstCount_fits)
  change c.actualState 1 w =
    (0+c.firstCount,BatchReplay.appendRows 0 c.firstCount 0 c.firstRows,c.firstMetadata,false) at h
  simpa only [zero_add] using h

theorem actualAnswers_first (w : c.actualInput) (i : Fin c.budget) (hi : i.val < c.firstCount) :
    c.actualAnswers w i = rowRead (c.firstRows i) w.2 := by
  let q := c.program.proposal 0 w.1 (c.actualAnswers w) (c.actualState 0 w)
  have hq : q = c.firstProposal := by unfold q BatchReplay.Program.proposal program; simp
  have hf : (c.actualState 0 w).used+q.count ≤ c.budget := by
    rw [hq]
    change 0+c.firstCount ≤ c.budget
    rw [zero_add]
    exact c.firstCount_fits
  let a : Fin q.count := ⟨i.val,show i.val < q.count from hq.symm ▸ hi⟩
  let k := BatchReplay.batchSlot (c.actualState 0 w).used hf a
  have hk : k = i := Fin.ext (Nat.zero_add i.val)
  have hl : BatchReplay.localSlot (c.actualState 0 w).used i = i := Fin.ext (Nat.sub_zero i.val)
  have hw := c.program.record_in_batch (c.feedback+1) 0 (Nat.succ_pos _) w rfl hf a
  change c.actualAnswers w k =
    rowRead (q.rows (BatchReplay.localSlot (c.actualState 0 w).used k)) w.2 at hw
  rwa [hk,hl,hq] at hw

theorem actualAnswers_pilot (w : c.actualInput) :
    c.actualAnswers w c.pilotSlot = ∑ i : Fin c.pilotCount, w.2 (Fin.natAdd c.searchCount i) := by
  rw [c.actualAnswers_first w c.pilotSlot (by
    change 0 < 1+c.blocks+c.remainder
    omega),c.firstRows_pilot,c.pilotRow_read]

theorem actualAnswers_root (w : c.actualInput) (b : Fin c.blocks) :
    c.actualAnswers w (c.rootSlot b) = rowRead (c.rootRow b) w.2 := by
  rw [c.actualAnswers_first w (c.rootSlot b) (by
    change 1+b.val < 1+c.blocks+c.remainder
    have h := b.isLt
    omega),c.firstRows_root]

theorem actualAnswers_remainder (w : c.actualInput) (i : Fin c.remainder) :
    c.actualAnswers w (c.remainderSlot i) = w.2 (c.remainderEmbedding i) := by
  rw [c.actualAnswers_first w (c.remainderSlot i) (Nat.add_lt_add_left i.isLt _),
    c.firstRows_remainder,rowRead_unit]

theorem actual_firstCount_le (w : c.actualInput) {j : ℕ} (hj : 1 ≤ j) :
    c.firstCount ≤ (c.actualState j w).used := by
  have h := c.program.replay_monotone (w.1,c.actualAnswers w) hj
  change (c.actualState 1 w).used ≤ (c.actualState j w).used at h
  rw [c.actual_first] at h
  exact h

theorem actualPrefix_pilotMean (w : c.actualInput) {j : ℕ} (hj : 1 ≤ j) :
    c.pilotMean (c.actualPrefix j w).2.2.2 =
      (∑ i : Fin c.pilotCount, w.2 (Fin.natAdd c.searchCount i))/c.pilotCount := by
  have hh : c.pilotSlot.val < (c.actualState j w).used :=
    (show 0 < c.firstCount by change 0 < 1+c.blocks+c.remainder; omega).trans_le
      (c.actual_firstCount_le w hj)
  change BatchReplay.prefixAnswers (c.actualState j w).used (c.actualAnswers w) c.pilotSlot /
    c.pilotCount = _
  rw [BatchReplay.prefixAnswers,ite_eq_left hh,c.actualAnswers_pilot]

theorem actual_proposal (w : c.actualInput) {j : ℕ} (hj : 0 < j) :
    c.program.proposal j w.1 (c.actualAnswers w) (c.actualState j w) =
      BatchReplay.packedProposal c.budget (c.childMask j (c.actualPrefix j w)) c.laterRows
        (c.childMetadata j (c.actualPrefix j w)) := by
  change (if j = 0 then c.firstProposal else _) = _
  exact ite_eq_right hj.ne'

theorem actual_accept (w : c.actualInput) {j : ℕ} (hj : 0 < j)
    (hs : (c.actualState j w).stopped = false)
    (hf : (c.actualState j w).used+slotCount (c.childMask j (c.actualPrefix j w)) ≤ c.budget) :
    let u := c.actualState j w
    let v := c.actualPrefix j w
    c.actualState (j+1) w =
      (u.used+slotCount (c.childMask j v),
        BatchReplay.appendRows u.used (slotCount (c.childMask j v)) u.rows
          (BatchReplay.packedRows c.budget (c.childMask j v) c.laterRows),
        c.childMetadata j v,false) := by
  let q := c.program.proposal j w.1 (c.actualAnswers w) (c.actualState j w)
  have hq := c.actual_proposal w hj
  have hfit : (c.actualState j w).used+q.count ≤ c.budget := by rw [show q = _ from hq]; exact hf
  have hh := c.program.advance_accept j w.1 (c.actualAnswers w) (c.actualState j w) hs hfit
  change c.actualState (j+1) w =
    ((c.actualState j w).used+q.count,
      BatchReplay.appendRows (c.actualState j w).used q.count (c.actualState j w).rows q.rows,
      q.metadata,false) at hh
  rw [show q = _ from hq] at hh
  exact hh

theorem actualAnswers_children (w : c.actualInput) {j : ℕ} (hj : 0 < j) (hjr : j ≤ c.feedback)
    (hs : (c.actualState j w).stopped = false)
    (hf : (c.actualState j w).used+slotCount (c.childMask j (c.actualPrefix j w)) ≤ c.budget)
    (i : Fin c.labelCount) :
    BatchReplay.packedAnswers (c.actualState j w).used (c.childMask j (c.actualPrefix j w))
        (c.actualAnswers w) i =
      if c.childMask j (c.actualPrefix j w) i = true then rowRead (c.laterRows i) w.2 else 0 := by
  have hq := c.actual_proposal w hj
  have hc := congrArg (fun q : BatchReplay.Proposal (Fin c.totalReports) c.metadataType c.budget =>
    q.count) hq
  have hr := congrArg (fun q : BatchReplay.Proposal (Fin c.totalReports) c.metadataType c.budget =>
    q.rows) hq
  apply c.program.record_in_packed_batch (c.feedback+1) j (Nat.lt_succ_of_le hjr) w
    (c.childMask j (c.actualPrefix j w)) c.laterRows hs
  · change (c.actualState j w).used+(c.program.proposal j w.1 (c.actualAnswers w)
      (c.actualState j w)).count ≤ c.budget
    rw [hc]
    exact hf
  · exact hc
  · exact hr

theorem actualAnswers_selected_child (w : c.actualInput) {j : ℕ} (hj : 0 < j)
    (hjr : j ≤ c.feedback) (hs : (c.actualState j w).stopped = false)
    (hf : (c.actualState j w).used+slotCount (c.childMask j (c.actualPrefix j w)) ≤ c.budget)
    (i : Fin c.labelCount) (hi : c.childMask j (c.actualPrefix j w) i = true) :
    c.answerAt ((c.actualState j w).used+(slotPerm (c.childMask j (c.actualPrefix j w)) i).val)
      (c.actualAnswers w) = rowRead (c.laterRows i) w.2 := by
  let mask := c.childMask j (c.actualPrefix j w)
  have hh := c.actualAnswers_children w hj hjr hs hf i
  rw [ite_eq_left hi,BatchReplay.packedAnswers_selected _ _ _ hf i hi] at hh
  have hlt : (c.actualState j w).used+(slotPerm mask i).val < c.budget :=
    (Nat.add_lt_add_left ((slotPerm_lt mask i).2 hi) _).trans_le hf
  unfold answerAt
  rw [dite_eq_left hlt]
  exact hh

end TreeSearchParameters
end
end V8.RealModel

