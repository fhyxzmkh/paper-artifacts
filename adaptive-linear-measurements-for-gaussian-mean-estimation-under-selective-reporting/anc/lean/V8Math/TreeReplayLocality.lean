import V8Math.TreeReplayFullPath

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

private theorem levelNode_cast_block {j k : ℕ} (h : j = k) (u : c.levelNode j) :
    (cast (congrArg c.levelNode h) u).1 = u.1 := by
  subst k
  rfl

theorem parentLabel_block (u : c.labelType) (hu : 0 < u.1.val) :
    (c.parentLabel u hu).2.1 = u.2.1 := by
  have h : u.1.val-1+1 = u.1.val := Nat.sub_add_cancel hu
  change (treeForestParent c.t gamma c.blockPower c.blocks (u.1.val-1)
    (cast (congrArg c.levelNode h.symm) u.2)).1 = u.2.1
  exact c.levelNode_cast_block h.symm u.2

theorem fullPath_block (u : c.labelType) (i : Fin c.labelCount) (hi : i ∈ c.fullPath u) :
    (c.labelIndex.symm i).2.1 = u.2.1 := by
  by_cases hu : 0 < u.1.val
  · rw [c.fullPath_child u hu,Finset.mem_insert] at hi
    let p := c.parentLabel u hu
    have hp : p.1.val < u.1.val := by rw [c.parentLabel_level]; omega
    rcases hi with he | hi
    · rw [he,Equiv.symm_apply_apply]
      exact c.parentLabel_block u hu
    · exact (fullPath_block p i hi).trans (c.parentLabel_block u hu)
  · rw [c.fullPath_root u (Nat.eq_zero_of_not_pos hu)] at hi
    exact (Finset.notMem_empty _ hi).elim
termination_by u.1.val
decreasing_by exact hp

theorem blockRow_read (u : c.labelType) (y : Reports c.totalReports) :
    rowRead (c.laterRows (c.labelIndex u)) y =
      ∑ i : Fin (2^treePowerAt c.t gamma c.blockPower u.1.val),
        y (c.completeEmbedding (u.2.1,treeBlockPartition c.t gamma c.blockPower u.1.val (u.2.2,i))) := by
  unfold laterRows
  rw [Equiv.symm_apply_apply,treeForestRow_read]
  rfl

theorem fullProbability_block_congr
    (y z : Reports c.totalReports) (i : Fin c.labelCount) (b : Fin c.blocks)
    (hi : (c.labelIndex.symm i).2.1 = b)
    (hreport : ∀ x : Fin c.blockSize, y (c.completeEmbedding (b,x)) = z (c.completeEmbedding (b,x)))
    (hpilot : (∑ x : Fin c.pilotCount, y (Fin.natAdd c.searchCount x)) =
      ∑ x : Fin c.pilotCount, z (Fin.natAdd c.searchCount x)) :
    c.fullProbability y i = c.fullProbability z i := by
  have hrow : rowRead (c.laterRows i) y = rowRead (c.laterRows i) z := by
    let u := c.labelIndex.symm i
    have hx : c.labelIndex u = i := c.labelIndex.apply_symm_apply _
    rw [← hx,c.blockRow_read u y,c.blockRow_read u z]
    apply Finset.sum_congr rfl
    intro x _
    change y (c.completeEmbedding ((c.labelIndex.symm i).2.1,_)) =
      z (c.completeEmbedding ((c.labelIndex.symm i).2.1,_))
    rw [hi]
    exact hreport _
  unfold fullProbability fullDeviation
  rw [hrow,hpilot]

theorem fullWeight_block_congr (w z : c.actualInput) (u : c.labelType) (b : Fin c.blocks)
    (hu : u.2.1 = b)
    (hseed : ∀ i : Fin c.labelCount, (c.labelIndex.symm i).2.1 = b → w.1 i = z.1 i)
    (hreport : ∀ x : Fin c.blockSize, w.2 (c.completeEmbedding (b,x)) = z.2 (c.completeEmbedding (b,x)))
    (hpilot : (∑ x : Fin c.pilotCount, w.2 (Fin.natAdd c.searchCount x)) =
      ∑ x : Fin c.pilotCount, z.2 (Fin.natAdd c.searchCount x)) :
    c.fullWeight w u = c.fullWeight z u := by
  let path := c.fullPath u
  have hb (i : Fin c.labelCount) (hi : i ∈ path) : (c.labelIndex.symm i).2.1 = b :=
    (c.fullPath_block u i hi).trans hu
  have hq (i : Fin c.labelCount) (hi : i ∈ path) :
      c.fullProbability w.2 i = c.fullProbability z.2 i :=
    c.fullProbability_block_congr w.2 z.2 i b (hb i hi) hreport hpilot
  have hv : w.1 ∈ Search.visitEvent path (c.fullProbability w.2) ↔
      z.1 ∈ Search.visitEvent path (c.fullProbability z.2) := by
    simp only [Search.visitEvent,Set.mem_pi,Set.mem_univ,true_implies]
    have he (i : Fin c.labelCount) :
        w.1 i ∈ (if i ∈ path then Iio (c.fullProbability w.2 i) else univ) ↔
        z.1 i ∈ (if i ∈ path then Iio (c.fullProbability z.2 i) else univ) := by
      by_cases hi : i ∈ path
      · rw [ite_eq_left hi,ite_eq_left hi,hq i hi,hseed i (hb i hi)]
      · simp only [ite_eq_right hi,Set.mem_univ]
    exact forall_congr' he
  by_cases h : w.1 ∈ Search.visitEvent path (c.fullProbability w.2)
  · unfold fullWeight Search.visitWeight
    rw [Set.indicator_of_mem h,Set.indicator_of_mem (hv.mp h)]
    exact congrArg Inv.inv (Finset.prod_congr rfl hq)
  · unfold fullWeight Search.visitWeight
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun hz => h (hv.mpr hz))]

end TreeSearchParameters
end
end V8.RealModel

