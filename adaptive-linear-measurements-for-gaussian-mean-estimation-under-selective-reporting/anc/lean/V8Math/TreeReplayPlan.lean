import V8Math.TreeReplaySetup

open MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 220000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

def depth : ℕ := by
  classical
  exact if h : ∃ j ≤ c.feedback, treePowerAt c.t gamma c.blockPower j = 0 then Nat.find h else c.feedback

theorem depth_le : c.depth ≤ c.feedback := by
  unfold depth
  split
  · exact (Nat.find_spec ‹∃ j ≤ c.feedback, treePowerAt c.t gamma c.blockPower j = 0›).1
  · rfl

theorem depth_finishes (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor) :
    treePowerAt c.t gamma c.blockPower c.depth = 0 := by
  have h : ∃ j ≤ c.feedback, treePowerAt c.t gamma c.blockPower j = 0 :=
    ⟨c.feedback,le_rfl,treeExample_finishes c.feedback ht hD⟩
  unfold depth
  rw [dite_eq_left h]
  exact (Nat.find_spec h).2

theorem depth_min (j : ℕ) (hj : j < c.depth) :
    treePowerAt c.t gamma c.blockPower j ≠ 0 := by
  intro hz
  have h : ∃ l ≤ c.feedback, treePowerAt c.t gamma c.blockPower l = 0 :=
    ⟨j,hj.le.trans c.depth_le,hz⟩
  have hm : c.depth ≤ j := by
    unfold depth
    rw [dite_eq_left h]
    exact Nat.find_min' h ⟨hj.le.trans c.depth_le,hz⟩
  exact (not_lt_of_ge hm) hj

abbrev replayInput := c.seedPoint × ℕ × c.metadataType × BatchReplay.Answers c.budget

def nodeSize (j : ℕ) : ℝ := (2:ℝ)^treePowerAt c.t gamma c.blockPower j

def smallProbability (j : ℕ) : ℝ :=
  1/(2*(2:ℝ)^treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j))

theorem smallProbability_pos (j : ℕ) : 0 < c.smallProbability j := by
  unfold smallProbability
  positivity

theorem smallProbability_le_one (j : ℕ) : c.smallProbability j ≤ 1 := by
  have h : (1:ℝ) ≤ (2:ℝ)^treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j) :=
    one_le_pow₀ (by norm_num)
  unfold smallProbability
  rw [div_le_iff₀ (by positivity)]
  linarith

def nodeDeviation (j : ℕ) (v : c.replayInput) (i : Fin c.labelCount) : ℝ :=
  |c.answerAt (v.2.2.1 i).1 v.2.2.2-c.nodeSize j*c.pilotMean v.2.2.2|

theorem nodeDeviation_meas (j : ℕ) (i : Fin c.labelCount) :
    Measurable (fun v : c.replayInput => c.nodeDeviation j v i) := by
  have hmeta : Measurable (fun v : c.replayInput => v.2.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hy : Measurable (fun v : c.replayInput => v.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact (continuous_id.abs.measurable : Measurable (fun x : ℝ => |x|)).comp ((c.answerAt_meas.comp ((measurable_fst.comp hmeta).prodMk hy)).sub
    (measurable_const.mul (c.pilotMean_meas.comp hy)))

def nodeProbability (j : ℕ) (v : c.replayInput) (i : Fin c.labelCount) : ℝ :=
  if c.t/2 < c.nodeDeviation j v i then 1 else c.smallProbability j

theorem nodeProbability_meas (j : ℕ) (i : Fin c.labelCount) :
    Measurable (fun v : c.replayInput => c.nodeProbability j v i) :=
  Measurable.ite (measurableSet_lt measurable_const (c.nodeDeviation_meas j i))
    measurable_const measurable_const

theorem nodeProbability_pos (j : ℕ) (v : c.replayInput) (i : Fin c.labelCount) :
    0 < c.nodeProbability j v i := by
  unfold nodeProbability
  split
  · exact zero_lt_one
  · exact c.smallProbability_pos j

abbrev expands (j : ℕ) (v : c.replayInput) (i : Fin c.labelCount) : Prop :=
  (v.2.2.1 i).1 < c.budget ∧
    (c.t/2 < c.nodeDeviation j v i ∨ v.1 i < c.smallProbability j)

theorem expands_meas (j : ℕ) (i : Fin c.labelCount) :
    MeasurableSet {v : c.replayInput | c.expands j v i} := by
  have hmeta : Measurable (fun v : c.replayInput => (v.2.2.1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp
      (measurable_snd.comp measurable_snd)))
  have hseed : Measurable (fun v : c.replayInput => v.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact (measurableSet_lt hmeta measurable_const).inter
    ((measurableSet_lt measurable_const (c.nodeDeviation_meas j i)).union
      (measurableSet_lt hseed measurable_const))

def childMaskAt (j : ℕ) (v : c.replayInput) (u : c.labelType) : Bool :=
  if h : u.1.val = j ∧ 0 < u.1.val then
    if c.expands (u.1.val-1) v (c.labelIndex (c.parentLabel u h.2)) then true else false
  else false

def childMask (j : ℕ) (v : c.replayInput) : SlotMask c.labelCount :=
  fun i => if j ≤ c.depth then c.childMaskAt j v (c.labelIndex.symm i) else false

private theorem childMaskAt_meas (j : ℕ) (u : c.labelType) :
    Measurable (fun v : c.replayInput => c.childMaskAt j v u) := by
  by_cases h : u.1.val = j ∧ 0 < u.1.val
  · simpa only [childMaskAt,dite_eq_left h] using
      (Measurable.ite (c.expands_meas (u.1.val-1) (c.labelIndex (c.parentLabel u h.2)))
        measurable_const measurable_const :
          Measurable (fun v : c.replayInput => if c.expands (u.1.val-1) v
            (c.labelIndex (c.parentLabel u h.2)) then true else false))
  · simpa only [childMaskAt,dite_eq_right h] using
      (measurable_const : Measurable (fun _ : c.replayInput => false))

theorem childMask_meas (j : ℕ) : Measurable (c.childMask j) := by
  apply Measurable.of_eval
  intro i
  by_cases hd : j ≤ c.depth
  · simp only [childMask,ite_eq_left hd]
    exact c.childMaskAt_meas j (c.labelIndex.symm i)
  · simpa only [childMask,ite_eq_right hd] using
      (measurable_const : Measurable (fun _ : c.replayInput => false))

theorem childMask_late (j : ℕ) (v : c.replayInput) (i : Fin c.labelCount) (hj : c.depth < j) :
    c.childMask j v i = false := ite_eq_right (not_le_of_gt hj)

theorem childMask_true (j : ℕ) (v : c.replayInput) (u : c.labelType)
    (hlevel : u.1.val = j) (hpos : 0 < u.1.val) (hd : j ≤ c.depth) :
    c.childMask j v (c.labelIndex u) = true ↔
      c.expands (u.1.val-1) v (c.labelIndex (c.parentLabel u hpos)) := by
  unfold childMask
  rw [ite_eq_left hd,Equiv.symm_apply_apply,childMaskAt,dite_eq_left ⟨hlevel,hpos⟩]
  by_cases hh : c.expands (u.1.val-1) v (c.labelIndex (c.parentLabel u hpos))
  · rw [ite_eq_left hh]
    exact ⟨fun _ => hh,fun _ => rfl⟩
  · rw [ite_eq_right hh]
    exact ⟨fun h => Bool.noConfusion h,fun h => False.elim (hh h)⟩

theorem childMask_level (j : ℕ) (v : c.replayInput) (i : Fin c.labelCount)
    (hi : c.childMask j v i = true) :
    (c.labelIndex.symm i).1.val = j ∧ 0 < (c.labelIndex.symm i).1.val := by
  by_contra hn
  by_cases hd : j ≤ c.depth
  · simp only [childMask,ite_eq_left hd,childMaskAt,dite_eq_right hn,Bool.false_eq_true] at hi
  · simp only [childMask,ite_eq_right hd,Bool.false_eq_true] at hi

def laterRows (i : Fin c.labelCount) : Fin c.totalReports → ℝ :=
  treeForestRow c.completeEmbedding (c.labelIndex.symm i).2

theorem laterRows_subsets (i : Fin c.labelCount) (x : Fin c.totalReports) :
    c.laterRows i x = 0 ∨ c.laterRows i x = 1 :=
  treeForestRow_legal _ _ _

def childMetadataAt (j : ℕ) (v : c.replayInput) (i : Fin c.labelCount) (u : c.labelType) : ℕ × ℝ :=
    if h : u.1.val = j ∧ 0 < u.1.val then
      let parent := c.labelIndex (c.parentLabel u h.2)
      if c.childMask j v i = true then
        (v.2.1+(slotPerm (c.childMask j v) i).val,
          (v.2.2.1 parent).2/c.nodeProbability (u.1.val-1) v parent)
      else v.2.2.1 i
    else v.2.2.1 i

def childMetadata (j : ℕ) (v : c.replayInput) : c.metadataType :=
  fun i => c.childMetadataAt j v i (c.labelIndex.symm i)

theorem childMetadata_meas (j : ℕ) : Measurable (c.childMetadata j) := by
  apply Measurable.of_eval
  intro i
  let u := c.labelIndex.symm i
  have hmeta (z : Fin c.labelCount) : Measurable (fun v : c.replayInput => v.2.2.1 z) :=
    (measurable_pi_apply z).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  by_cases h : u.1.val = j ∧ 0 < u.1.val
  · let parent := c.labelIndex (c.parentLabel u h.2)
    have hused : Measurable (fun v : c.replayInput => v.2.1) :=
      measurable_fst.comp measurable_snd
    have hposition : Measurable (fun v : c.replayInput => (slotPerm (c.childMask j v) i).val) :=
      (measurable_of_countable (fun mask : SlotMask c.labelCount => (slotPerm mask i).val)).comp
        (c.childMask_meas j)
    have hm : MeasurableSet {v : c.replayInput | c.childMask j v i = true} :=
      ((measurable_pi_apply i).comp (c.childMask_meas j)) (measurableSet_singleton true)
    have hg : Measurable (fun v : c.replayInput =>
        if c.childMask j v i = true then
          (v.2.1+(slotPerm (c.childMask j v) i).val,
            (v.2.2.1 parent).2/c.nodeProbability (u.1.val-1) v parent)
        else v.2.2.1 i) :=
      Measurable.ite hm ((hused.add hposition).prodMk
        ((measurable_snd.comp (hmeta parent)).div (c.nodeProbability_meas (u.1.val-1) parent))) (hmeta i)
    simpa only [childMetadata,childMetadataAt,u,dite_eq_left h,parent] using hg
  · simpa only [childMetadata,childMetadataAt,u,dite_eq_right h] using hmeta i

theorem childMetadata_unselected (j : ℕ) (v : c.replayInput) (i : Fin c.labelCount)
    (hi : c.childMask j v i ≠ true) : c.childMetadata j v i = v.2.2.1 i := by
  unfold childMetadata childMetadataAt
  by_cases h : (c.labelIndex.symm i).1.val = j ∧ 0 < (c.labelIndex.symm i).1.val
  · simp only [dite_eq_left h,ite_eq_right hi]
  · rw [dite_eq_right h]

theorem childMetadata_selected (j : ℕ) (v : c.replayInput) (u : c.labelType)
    (hi : c.childMask j v (c.labelIndex u) = true) (hpos : 0 < u.1.val) :
    c.childMetadata j v (c.labelIndex u) =
      (v.2.1+(slotPerm (c.childMask j v) (c.labelIndex u)).val,
        (v.2.2.1 (c.labelIndex (c.parentLabel u hpos))).2/
          c.nodeProbability (u.1.val-1) v (c.labelIndex (c.parentLabel u hpos))) := by
  have h := c.childMask_level j v (c.labelIndex u) hi
  rw [Equiv.symm_apply_apply] at h
  unfold childMetadata
  rw [Equiv.symm_apply_apply]
  rw [childMetadataAt,dite_eq_left h,ite_eq_left hi]

def program : BatchReplay.Program (Fin c.totalReports) c.seedPoint c.metadataType c.budget where
  initial := fun _ => c.emptyMetadata
  initial_meas := measurable_const
  propose := fun j v => if j = 0 then c.firstProposal else
    BatchReplay.packedProposal c.budget (c.childMask j v) c.laterRows (c.childMetadata j v)
  propose_meas := by
    intro j
    by_cases hj : j = 0
    · simpa only [ite_eq_left hj] using
        (measurable_const : Measurable (fun _ : c.replayInput => c.firstProposal))
    · simpa only [ite_eq_right hj,Function.comp_def] using
        (BatchReplay.packedProposal_meas (Fin c.totalReports) c.metadataType c.budget c.labelCount).comp
          ((c.childMask_meas j).prodMk (measurable_const.prodMk (c.childMetadata_meas j)))

theorem program_subsets (j : ℕ) (v : c.replayInput) (i : Fin c.budget) (x : Fin c.totalReports) :
    ((c.program.propose j v).rows i x = 0) ∨ ((c.program.propose j v).rows i x = 1) := by
  change (if j = 0 then c.firstProposal else
    BatchReplay.packedProposal c.budget (c.childMask j v) c.laterRows (c.childMetadata j v)).rows i x = 0 ∨
    (if j = 0 then c.firstProposal else
    BatchReplay.packedProposal c.budget (c.childMask j v) c.laterRows (c.childMetadata j v)).rows i x = 1
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    exact c.firstRows_subsets i x
  · rw [ite_eq_right hj]
    exact BatchReplay.packedRows_subsets _ _ c.laterRows_subsets i x

end TreeSearchParameters
end
end V8.RealModel

