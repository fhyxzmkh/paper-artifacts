import V8Math.TreeReplayValid
import V8Math.TreeWeightedDecoder

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

def finalLabel (i : TreeForestLeaf c.blockPower c.blocks) : c.labelType :=
  ⟨⟨c.depth,Nat.lt_succ_of_le c.depth_le⟩,treeForestNodeOf c.t gamma c.blockPower c.blocks c.depth i⟩

def decodedWeight (v : c.replayInput) (i : Fin c.searchCount) : ℝ :=
  match (treeReportsSplit c.searchCount c.blockPower).symm i with
  | Sum.inl leaf => (v.2.2.1 (c.labelIndex (c.finalLabel leaf))).2
  | Sum.inr _ => 1

def decodedReport (v : c.replayInput) (i : Fin c.searchCount) : ℝ :=
  match (treeReportsSplit c.searchCount c.blockPower).symm i with
  | Sum.inl leaf => c.answerAt (v.2.2.1 (c.labelIndex (c.finalLabel leaf))).1 v.2.2.2
  | Sum.inr u => v.2.2.2 (c.remainderSlot u)

theorem decodedWeight_meas : Measurable c.decodedWeight := by
  apply Measurable.of_eval
  intro i
  unfold decodedWeight
  split
  · exact measurable_snd.comp ((measurable_pi_apply _).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  · exact measurable_const

theorem decodedReport_meas : Measurable c.decodedReport := by
  apply Measurable.of_eval
  intro i
  have hy : Measurable (fun v : c.replayInput => v.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  unfold decodedReport
  split
  · exact c.answerAt_meas.comp ((measurable_fst.comp ((measurable_pi_apply _).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk hy)
  · exact (measurable_pi_apply _).comp hy

def lowerCutoff : ℝ := c.t-1-3/c.t

def readout (v : c.replayInput) : ℝ :=
  Ranks.weightedTailMidpoint c.selectCount c.lowerCutoff (c.decodedWeight v) (c.decodedReport v)

theorem readout_meas : @Measurable c.replayInput ℝ inferInstance inferInstance c.readout := by
  let m := fun p : Reports c.searchCount × Reports c.searchCount =>
    Ranks.weightedTailMidpoint c.selectCount c.lowerCutoff p.1 p.2
  let f := fun x : c.replayInput => (c.decodedWeight x,c.decodedReport x)
  have hm : Measurable m := Ranks.weightedTailMidpoint_meas c.searchCount c.selectCount c.lowerCutoff
  have hf : Measurable f := c.decodedWeight_meas.prodMk c.decodedReport_meas
  change Measurable (m ∘ f)
  exact hm.comp hf

/-- The strategy queries only proposed subset rows and fits in the declared feedback batches. -/
def strategy : QueryStrategy c.totalReports c.budget where
  seed := c.seed
  policy := c.program.linearPolicy (c.feedback+1)
  decode := c.program.decode (c.feedback+1) c.readout
  meas := c.program.decode_meas (c.feedback+1) c.readout_meas

theorem strategy_fits : c.strategy.Fits (c.feedback+1) :=
  c.program.toStrategy_fits (seed := c.seed) (c.feedback+1) c.readout_meas

theorem strategy_subsets : c.strategy.Subsets :=
  c.program.toStrategy_subsets (seed := c.seed) (c.feedback+1) c.readout_meas c.program_subsets

theorem laterRows_leaf_read (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (leaf : TreeForestLeaf c.blockPower c.blocks) (y : Reports c.totalReports) :
    rowRead (c.laterRows (c.labelIndex (c.finalLabel leaf))) y = y (c.completeEmbedding leaf) := by
  unfold laterRows
  rw [Equiv.symm_apply_apply]
  let node := (c.finalLabel leaf).2
  have hmem := (treeForestMembers_iff c.completeEmbedding node leaf).2 rfl
  have hcard : (treeForestMembers c.completeEmbedding node).card = 1 := by
    rw [treeForestMembers_card]
    change 2^treePowerAt c.t gamma c.blockPower c.depth = 1
    rw [c.depth_finishes ht hD,pow_zero]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hcard
  have hx' : c.completeEmbedding leaf = x := by simpa only [hx,Finset.mem_singleton] using hmem
  have hs : treeForestMembers c.completeEmbedding node = {c.completeEmbedding leaf} := by rw [hx,hx']
  change rowRead (treeForestRow c.completeEmbedding node) y = y (c.completeEmbedding leaf)
  unfold rowRead treeForestRow
  rw [hs]
  simp only [Finset.mem_singleton,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true]

theorem decodedReport_correct (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (w : c.actualInput) (i : Fin c.searchCount)
    (hi : c.decodedWeight (c.actualPrefix (c.feedback+1) w) i ≠ 0) :
    c.decodedReport (c.actualPrefix (c.feedback+1) w) i = w.2 (c.searchEmbedding i) := by
  rcases h : (treeReportsSplit c.searchCount c.blockPower).symm i with leaf | u
  · let li := c.labelIndex (c.finalLabel leaf)
    have he : c.completeEmbedding leaf = c.searchEmbedding i :=
      congrArg c.searchEmbedding (by
        change treeReportsSplit c.searchCount c.blockPower (Sum.inl leaf) = i
        rw [← h,Equiv.apply_symm_apply])
    have hslot : ((c.actualState (c.feedback+1) w).metadata li).1 < c.budget := by
      have hh := c.actualState_node w le_rfl li
      rcases hh with hh | hh
      · exfalso
        apply hi
        unfold decodedWeight
        rw [h]
        change ((c.actualState (c.feedback+1) w).metadata li).2 = 0
        rw [hh]
      · exact hh.1.trans_le (c.program.replay_bounded _ _)
    unfold decodedReport
    rw [h]
    change c.answerAt ((c.actualPrefix (c.feedback+1) w).2.2.1 li).1
      (c.actualPrefix (c.feedback+1) w).2.2.2 = _
    rw [c.actualPrefix_node w le_rfl li hslot,c.laterRows_leaf_read ht hD leaf,he]
  · have he : c.remainderEmbedding u = c.searchEmbedding i :=
      congrArg c.searchEmbedding (by
        change treeReportsSplit c.searchCount c.blockPower (Sum.inr u) = i
        rw [← h,Equiv.apply_symm_apply])
    have hslot : (c.remainderSlot u).val < (c.actualState (c.feedback+1) w).used :=
      (Nat.add_lt_add_left u.isLt (1+c.blocks)).trans_le (c.actual_firstCount_le w (Nat.succ_pos _))
    unfold decodedReport
    rw [h]
    change BatchReplay.prefixAnswers (c.actualState (c.feedback+1) w).used
      (c.actualAnswers w) (c.remainderSlot u) = _
    rw [BatchReplay.prefixAnswers,ite_eq_left hslot,c.actualAnswers_remainder,he]

theorem strategy_output_abort (w : c.actualInput)
    (hs : (c.actualState (c.feedback+1) w).stopped = true) :
    c.strategy.output w = 0 :=
  c.program.toStrategy_output_abort (seed := c.seed) (c.feedback+1) c.readout_meas w hs

/-- On acceptance the single weighted leaf array serves both tail counts. -/
theorem strategy_output_complete (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (w : c.actualInput) (hs : (c.actualState (c.feedback+1) w).stopped = false) :
    c.strategy.output w =
      clipLocation (Ranks.weightedTailMidpoint c.selectCount c.lowerCutoff
        (c.decodedWeight (c.actualPrefix (c.feedback+1) w)) (w.2 ∘ c.searchEmbedding)) := by
  have h := c.program.toStrategy_output_complete (seed := c.seed) (c.feedback+1)
    c.readout_meas w hs
  change c.strategy.output w = clipLocation (c.readout (c.actualPrefix (c.feedback+1) w)) at h
  rw [h,readout]
  congr 1
  exact Ranks.weightedTailMidpoint_congr_reports _ _ _ _ _
    (fun i hi => c.decodedReport_correct ht hD w i hi)

end TreeSearchParameters
end
end V8.RealModel

