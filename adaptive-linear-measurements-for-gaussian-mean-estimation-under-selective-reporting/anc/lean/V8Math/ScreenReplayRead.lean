import V8Math.ScreenReplay

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace V8.RealModel
noncomputable section
namespace ScreenReadPlan

variable {N m : ℕ} (c : ScreenReadPlan N m) {S : Type} [MeasurableSpace S]

def record (w : S × Reports N) : BatchReplay.Answers m :=
  ((c.program S).linearPolicy 2).record w

def diffs (y : BatchReplay.Answers m) (i : Fin c.pairs) : ℝ :=
  y ⟨i.val,i.isLt.trans_le c.pairs_fit⟩

theorem record_first_state (w : S × Reports N) :
    (c.program S).replay 1 (w.1,c.record w) =
      (c.pairs,BatchReplay.appendRows 0 c.pairs 0 c.firstRows,fun _ => false,false) := by
  have h := (c.program S).advance_accept 0 w.1 (c.record w)
    ((c.program S).replay 0 (w.1,c.record w)) rfl
    (show 0+c.pairs ≤ m by simpa only [zero_add] using c.pairs_fit)
  change (c.program S).replay 1 (w.1,c.record w) =
    (0+c.pairs,BatchReplay.appendRows 0 c.pairs 0 c.firstRows,fun _ => false,false) at h
  simpa only [zero_add] using h

theorem record_diff (w : S × Reports N) (i : Fin c.pairs) :
    c.diffs (c.record w) i = w.2 (c.left i)-w.2 (c.right i) := by
  let p := c.program S
  let z := (w.1,c.record w)
  let u := p.replay 0 z
  let q := p.proposal 0 z.1 z.2 u
  have hq : q = (c.pairs,c.firstRows,fun _ => false) := by
    unfold q BatchReplay.Program.proposal p program
    simp only [ite_true]
  let j : Fin q.count := ⟨i.val,show i.val < q.count from hq.symm ▸ i.isLt⟩
  have hf : u.used+q.count ≤ m := by
    rw [hq]
    change 0+c.pairs ≤ m
    simpa only [zero_add] using c.pairs_fit
  have h := p.record_in_batch 2 0 (by decide) w rfl hf j
  have e : BatchReplay.batchSlot u.used hf j = ⟨i.val,i.isLt.trans_le c.pairs_fit⟩ :=
    Fin.ext (Nat.zero_add i.val)
  have e' : BatchReplay.localSlot u.used (⟨i.val,i.isLt.trans_le c.pairs_fit⟩ : Fin m) =
    ⟨i.val,i.isLt.trans_le c.pairs_fit⟩ := Fin.ext (Nat.sub_zero i.val)
  change c.record w (BatchReplay.batchSlot u.used hf j) =
    rowRead (q.rows (BatchReplay.localSlot u.used (BatchReplay.batchSlot u.used hf j))) w.2 at h
  rw [e,e',hq] at h
  change c.diffs (c.record w) i = rowRead (c.firstRows ⟨i.val,i.isLt.trans_le c.pairs_fit⟩) w.2 at h
  rw [firstRows,dite_eq_left i.isLt,rowRead_sub,rowRead_unit,rowRead_unit] at h
  exact h

theorem primeMask_prefix (y : BatchReplay.Answers m) :
    c.secondMask (BatchReplay.prefixAnswers c.pairs y) = c.secondMask y := by
  apply congrArg c.secondMaskFromQualification
  funext i
  rw [qualified,qualified,BatchReplay.prefixAnswers,ite_eq_left i.isLt]

def selectedRead (y : BatchReplay.Answers m) (i : Fin c.candidateCount) : ℝ :=
  BatchReplay.packedAnswers c.pairs (c.secondMask y) y i

theorem record_second (w : S × Reports N) (i : Fin c.candidateCount) :
    c.selectedRead (c.record w) i =
      if c.secondMask (c.record w) i = true then rowRead (c.secondRows i) w.2 else 0 := by
  let p := c.program S
  let z := (w.1,c.record w)
  let u := p.replay 1 z
  let a := c.secondMask z.2
  let q := p.proposal 1 z.1 z.2 u
  have hu : u =
      (c.pairs,BatchReplay.appendRows 0 c.pairs 0 c.firstRows,fun _ => false,false) := c.record_first_state w
  have hstop : u.stopped = false := by rw [hu]
  have hused : u.used = c.pairs := by rw [hu]
  have hq : q = BatchReplay.packedProposal m a c.secondRows a := by
    unfold q BatchReplay.Program.proposal p program
    simp only [Nat.one_ne_zero,ite_false]
    rw [hused,c.primeMask_prefix]
  have hfit : u.used+q.count ≤ m := by
    rw [hused,hq]
    exact c.secondMask_fits z.2
  have hcount : q.count = slotCount a := by rw [hq]; rfl
  have hrows : q.rows = BatchReplay.packedRows m a c.secondRows := by rw [hq]; rfl
  have h := p.record_in_packed_batch 2 1 (by decide) w a c.secondRows hstop hfit hcount hrows i
  change BatchReplay.packedAnswers u.used a z.2 i =
    (if a i = true then rowRead (c.secondRows i) w.2 else 0) at h
  rw [hused] at h
  exact h

theorem record_left_recovered (w : S × Reports N) (i : Fin c.pairs)
    (hi : c.secondMask (c.record w) (Fin.castAdd (28*(c.correctionSize-1)) i) = true) :
    c.selectedRead (c.record w) (Fin.castAdd (28*(c.correctionSize-1)) i) = w.2 (c.left i) := by
  rw [c.record_second w,ite_eq_left hi,secondRows,Fin.addCases_left,rowRead_unit]

theorem record_right_recovered (w : S × Reports N) (i : Fin c.pairs)
    (hi : c.secondMask (c.record w) (Fin.castAdd (28*(c.correctionSize-1)) i) = true) :
    c.selectedRead (c.record w) (Fin.castAdd (28*(c.correctionSize-1)) i) -
      c.diffs (c.record w) i = w.2 (c.right i) := by
  rw [c.record_left_recovered w i hi,c.record_diff w i,sub_sub_cancel]

theorem record_correction (w : S × Reports N) (i : Fin (28*(c.correctionSize-1)))
    (hi : c.secondMask (c.record w) (Fin.natAdd c.pairs i) = true) :
    c.selectedRead (c.record w) (Fin.natAdd c.pairs i) = w.2 (c.correction i) := by
  rw [c.record_second w,ite_eq_left hi,secondRows,Fin.addCases_right,rowRead_unit]

end ScreenReadPlan
end
end V8.RealModel
