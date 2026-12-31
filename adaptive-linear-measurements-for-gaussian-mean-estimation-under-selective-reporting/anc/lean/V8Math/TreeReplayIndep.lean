import V8Math.TreeReplayCost
import V8Math.TreeReplayLocality
import V8Math.SearchJoint

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem fullProbability_meas (i : Fin c.labelCount) :
    Measurable (fun y : Reports c.totalReports => c.fullProbability y i) := by
  have hr : Measurable (fun y : Reports c.totalReports => rowRead (c.laterRows i) y) := by
    unfold rowRead
    exact Finset.measurable_fun_sum _ (fun j _ => (measurable_pi_apply j).const_mul _)
  have hp : Measurable (fun y : Reports c.totalReports =>
      (∑ j : Fin c.pilotCount, y (Fin.natAdd c.searchCount j))/c.pilotCount) :=
    (Finset.measurable_fun_sum _ (fun j _ => measurable_pi_apply (Fin.natAdd c.searchCount j))).div_const _
  have hd : Measurable (fun y : Reports c.totalReports => c.fullDeviation y i) :=
    (continuous_id.abs.measurable : Measurable (fun x : ℝ => |x|)).comp
      (hr.sub (hp.const_mul (c.nodeSize (c.labelIndex.symm i).1.val)))
  exact Measurable.ite (measurableSet_lt measurable_const hd) measurable_const measurable_const

theorem fullWeight_meas (u : c.labelType) : Measurable (fun w : c.actualInput => c.fullWeight w u) := by
  let f := fun z : Reports c.totalReports × c.seedPoint =>
    Search.visitWeight (c.fullPath u) (c.fullProbability z.1) z.2
  have hf : Measurable f := Search.visitWeight_prod_meas (c.fullPath u) c.fullProbability_meas
  let g : c.actualInput → Reports c.totalReports × c.seedPoint := fun w => (w.2,w.1)
  have hg : Measurable g := measurable_snd.prodMk measurable_fst
  change Measurable (f ∘ g)
  exact hf.comp hg

theorem blockCost_meas (b : Fin c.blocks) : Measurable (fun w : c.actualInput => c.blockCost w b) := by
  unfold blockCost
  refine Finset.measurable_fun_sum _ (fun j _ => ?_)
  unfold blockLevelCost
  by_cases hj : j.val ≤ c.depth
  · simp only [ite_eq_left hj]
    refine Finset.measurable_fun_sum _ (fun n _ => ?_)
    exact Measurable.ite ((measurableSet_eq_fun (c.fullWeight_meas ⟨j,(b,n)⟩) measurable_const).compl)
      measurable_const measurable_const
  · simp only [ite_eq_right hj]
    exact measurable_const

theorem blockCost_congr (w z : c.actualInput) (b : Fin c.blocks)
    (hseed : ∀ i : Fin c.labelCount, (c.labelIndex.symm i).2.1 = b → w.1 i = z.1 i)
    (hreport : ∀ x : Fin c.blockSize, w.2 (c.completeEmbedding (b,x)) = z.2 (c.completeEmbedding (b,x)))
    (hpilot : (∑ x : Fin c.pilotCount, w.2 (Fin.natAdd c.searchCount x)) =
      ∑ x : Fin c.pilotCount, z.2 (Fin.natAdd c.searchCount x)) :
    c.blockCost w b = c.blockCost z b := by
  unfold blockCost
  apply Finset.sum_congr rfl
  intro j _
  unfold blockLevelCost
  split
  · apply Finset.sum_congr rfl
    intro n _
    rw [c.fullWeight_block_congr w z ⟨j,(b,n)⟩ b rfl hseed hreport hpilot]
  · rfl

abbrev blockCoord := ((j : Fin (c.feedback+1)) × Fin (treeLevelNodes c.t gamma c.blockPower j.val)) ⊕
  Fin c.blockSize

abbrev blockData := c.blockCoord → ℝ

def assembleSearch (remainder : Reports c.remainder) (x : Fin c.blocks → c.blockData)
    (i : Fin c.searchCount) : ℝ :=
  match (treeReportsSplit c.searchCount c.blockPower).symm i with
  | Sum.inl leaf => x leaf.1 (Sum.inr leaf.2)
  | Sum.inr u => remainder u

def assembleBlocks (pilot : Reports c.pilotCount) (remainder : Reports c.remainder)
    (x : Fin c.blocks → c.blockData) : c.actualInput :=
  (fun i => let u := c.labelIndex.symm i; x u.2.1 (Sum.inl ⟨u.1,u.2.2⟩),
    Fin.addCases (c.assembleSearch remainder x) pilot)

theorem assembleBlocks_meas (pilot : Reports c.pilotCount) (remainder : Reports c.remainder) :
    Measurable (c.assembleBlocks pilot remainder) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · apply Measurable.of_eval
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left,assembleSearch]
      split
      · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
      · exact measurable_const
    · simp only [Fin.addCases_right]
      exact measurable_const

theorem assembleBlocks_pilot (pilot : Reports c.pilotCount) (remainder : Reports c.remainder)
    (x : Fin c.blocks → c.blockData) (j : Fin c.pilotCount) :
    (c.assembleBlocks pilot remainder x).2 (Fin.natAdd c.searchCount j) = pilot j := by
  simp only [assembleBlocks,Fin.addCases_right]

theorem assembleBlocks_report (pilot : Reports c.pilotCount) (remainder : Reports c.remainder)
    (x : Fin c.blocks → c.blockData) (b : Fin c.blocks) (i : Fin c.blockSize) :
    (c.assembleBlocks pilot remainder x).2 (c.completeEmbedding (b,i)) = x b (Sum.inr i) := by
  change Fin.addCases (motive := fun _ => ℝ) (c.assembleSearch remainder x) pilot
    (Fin.castAdd c.pilotCount (treeReportsSplit c.searchCount c.blockPower (Sum.inl (b,i)))) = _
  rw [Fin.addCases_left,assembleSearch,Equiv.symm_apply_apply]

def insertBlock (b : Fin c.blocks) (u : c.blockData) : Fin c.blocks → c.blockData :=
  fun k i => if k = b then u i else 0

theorem insertBlock_meas (b : Fin c.blocks) : Measurable (c.insertBlock b) := by
  apply Measurable.of_eval
  intro k
  apply Measurable.of_eval
  intro i
  by_cases hk : k = b
  · simpa only [insertBlock,ite_eq_left hk] using
      (measurable_pi_apply i : Measurable (fun u : c.blockData => u i))
  · simpa only [insertBlock,ite_eq_right hk] using
      (measurable_const : Measurable (fun _ : c.blockData => (0:ℝ)))

def localBlockCost (pilot : Reports c.pilotCount) (remainder : Reports c.remainder)
    (b : Fin c.blocks) (u : c.blockData) : ℕ :=
  c.blockCost (c.assembleBlocks pilot remainder (c.insertBlock b u)) b

theorem localBlockCost_meas (pilot : Reports c.pilotCount) (remainder : Reports c.remainder)
    (b : Fin c.blocks) : Measurable (c.localBlockCost pilot remainder b) := by
  exact (c.blockCost_meas b).comp ((c.assembleBlocks_meas pilot remainder).comp (c.insertBlock_meas b))

theorem assembleBlocks_cost (pilot : Reports c.pilotCount) (remainder : Reports c.remainder)
    (x : Fin c.blocks → c.blockData) (b : Fin c.blocks) :
    c.blockCost (c.assembleBlocks pilot remainder x) b = c.localBlockCost pilot remainder b (x b) := by
  unfold localBlockCost
  apply c.blockCost_congr _ _ b
  · intro i hi
    change x (c.labelIndex.symm i).2.1 (Sum.inl ⟨(c.labelIndex.symm i).1,(c.labelIndex.symm i).2.2⟩) =
      (if (c.labelIndex.symm i).2.1 = b then x b (Sum.inl ⟨(c.labelIndex.symm i).1,(c.labelIndex.symm i).2.2⟩) else 0)
    rw [ite_eq_left hi]
    exact congrArg (fun k => x k (Sum.inl ⟨(c.labelIndex.symm i).1,(c.labelIndex.symm i).2.2⟩)) hi
  · intro i
    rw [c.assembleBlocks_report,c.assembleBlocks_report,insertBlock,ite_eq_left rfl]
  · apply Finset.sum_congr rfl
    intro i _
    rw [c.assembleBlocks_pilot,c.assembleBlocks_pilot]

def blockCoordinateLaw (p : Measure ℝ) : c.blockCoord → Measure ℝ :=
  Sum.elim (fun _ => uniformCoin) (fun _ => p)

instance blockCoordinateLaw_prob (p : Measure ℝ) [IsProbabilityMeasure p] (i : c.blockCoord) :
    IsProbabilityMeasure (c.blockCoordinateLaw p i) := by
  cases i
  · change IsProbabilityMeasure uniformCoin
    infer_instance
  · change IsProbabilityMeasure p
    infer_instance

/-- After fixing the pilot and the directly read remainder, each block cost uses its own
independent reports and seed coordinates. -/
theorem blockCost_iIndep (p : Measure ℝ) [IsProbabilityMeasure p]
    (pilot : Reports c.pilotCount) (remainder : Reports c.remainder) :
    iIndepFun (fun b x => c.blockCost (c.assembleBlocks pilot remainder x) b)
      (Measure.pi fun _ : Fin c.blocks => Measure.pi (c.blockCoordinateLaw p)) := by
  simp only [c.assembleBlocks_cost]
  apply iIndepFun_pi
  intro i
  exact (c.localBlockCost_meas pilot remainder i).aemeasurable

end TreeSearchParameters
end
end V8.RealModel

