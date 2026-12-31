import V8Math.TreeReplayIndep
import V8Math.TreeCost

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

def blockLevelMean (y : Reports c.totalReports) (b : Fin c.blocks) (j : Fin (c.feedback+1)) : ℝ :=
  ∑ i : Fin (treeLevelNodes c.t gamma c.blockPower j.val),
    Search.visitProbability (c.fullPath ⟨j,(b,i)⟩) (c.fullProbability y)

theorem fullWeight_ne_zero (w : c.actualInput) (u : c.labelType) :
    c.fullWeight w u ≠ 0 ↔ w.1 ∈ Search.visitEvent (c.fullPath u) (c.fullProbability w.2) := by
  by_cases h : w.1 ∈ Search.visitEvent (c.fullPath u) (c.fullProbability w.2)
  · unfold fullWeight Search.visitWeight
    rw [Set.indicator_of_mem h]
    exact ⟨fun _ => h,fun _ => inv_ne_zero (Search.visit_probability_pos _
      (fun i => (c.fullProbability_range w.2 i).1)).ne'⟩
  · unfold fullWeight Search.visitWeight
    rw [Set.indicator_of_notMem h]
    simp [h]

theorem blockLevelCost_coin_mean (y : Reports c.totalReports) (b : Fin c.blocks)
    (j : Fin (c.feedback+1)) (hj : j.val ≤ c.depth) :
    (∫ s : c.seedPoint, (c.blockLevelCost (s,y) b j : ℝ) ∂uniformSample c.labelCount) =
      c.blockLevelMean y b j := by
  let L := Fin (treeLevelNodes c.t gamma c.blockPower j.val)
  let E := fun i : L => Search.visitEvent (c.fullPath ⟨j,(b,i)⟩) (c.fullProbability y)
  have hm (i : L) : MeasurableSet (E i) := Search.visitEvent_meas _ _
  have he (s : c.seedPoint) :
      (c.blockLevelCost (s,y) b j : ℝ) = ∑ i : L, (E i).indicator (fun _ => (1:ℝ)) s := by
    unfold blockLevelCost
    rw [ite_eq_left hj,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : s ∈ E i
    · rw [Set.indicator_of_mem h,ite_eq_left ((c.fullWeight_ne_zero (s,y) ⟨j,(b,i)⟩).mpr h)]
      norm_num
    · rw [Set.indicator_of_notMem h,ite_eq_right (fun hn =>
        h ((c.fullWeight_ne_zero (s,y) ⟨j,(b,i)⟩).mp hn))]
      norm_num
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hm i))]
  unfold blockLevelMean
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul,mul_one]
  exact Search.visit_probability _ (fun k => ⟨(c.fullProbability_range y k).1.le,
    (c.fullProbability_range y k).2⟩)

theorem blockLevelMean_next (y : Reports c.totalReports) (b : Fin c.blocks) (j : Fin c.feedback) :
    c.blockLevelMean y b j.succ =
      (2:ℝ)^treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j.val)*
        ∑ i : Fin (treeLevelNodes c.t gamma c.blockPower j.val),
          let u : c.labelType := ⟨j.castSucc,(b,i)⟩
          Search.visitProbability (c.fullPath u) (c.fullProbability y)*
            c.fullProbability y (c.labelIndex u) := by
  let e := treeBlockChildren c.t gamma c.blockPower j.val
  let p := treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j.val)
  let L := Fin (treeLevelNodes c.t gamma c.blockPower j.val)
  have hparent (i : L) (k : Fin (2^p)) :
      c.parentLabel ⟨j.succ,(b,e (i,k))⟩ (Nat.succ_pos j.val) = ⟨j.castSucc,(b,i)⟩ := by
    have he : treeForestChildren c.t gamma c.blockPower c.blocks j.val ((b,i),k) = (b,e (i,k)) := rfl
    have hf := treeForestParent_child (t := c.t) (γ := gamma) (a := c.blockPower) (j := j.val)
      (b,i) k
    rw [he] at hf
    change (⟨j.castSucc,treeForestParent c.t gamma c.blockPower c.blocks j.val (b,e (i,k))⟩ :
      c.labelType) = ⟨j.castSucc,(b,i)⟩
    rw [hf]
  unfold blockLevelMean
  change (∑ v : Fin (treeLevelNodes c.t gamma c.blockPower (j.val+1)),
    Search.visitProbability (c.fullPath ⟨j.succ,(b,v)⟩) (c.fullProbability y)) =
      (2:ℝ)^p * _
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let u : c.labelType := ⟨j.castSucc,(b,i)⟩
  let idx := c.labelIndex u
  have hn : idx ∉ c.fullPath u := by
    intro h
    have hh := c.fullPath_levels u idx h
    rw [show c.labelIndex.symm idx = u from c.labelIndex.symm_apply_apply u] at hh
    exact (Nat.lt_irrefl _) hh
  have hpath (k : Fin (2^p)) : c.fullPath ⟨j.succ,(b,e (i,k))⟩ =
      insert idx (c.fullPath u) := by
    rw [c.fullPath_child _ (Nat.succ_pos j.val),hparent i k]
  simp_rw [hpath,Search.visitProbability_insert hn,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem blockLevelMean_next_le (y : Reports c.totalReports) (b : Fin c.blocks)
    (j : Fin c.feedback) :
    c.blockLevelMean y b j.succ ≤ c.blockLevelMean y b j.castSucc/2+
      ∑ i : Fin (treeLevelNodes c.t gamma c.blockPower j.val),
        if c.t/2 < c.fullDeviation y (c.labelIndex ⟨j.castSucc,(b,i)⟩) then
          (2:ℝ)^treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j.val)
        else 0 := by
  let g := (2:ℕ)^treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j.val)
  have hg : 0 < g := by dsimp [g]; positivity
  have hgR : (g:ℝ) = (2:ℝ)^treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j.val) := by
    exact_mod_cast rfl
  rw [c.blockLevelMean_next,← hgR,Finset.mul_sum]
  unfold blockLevelMean
  let L := Fin (treeLevelNodes c.t gamma c.blockPower j.val)
  let r := fun i : L => Search.visitProbability (c.fullPath ⟨j.castSucc,(b,i)⟩) (c.fullProbability y)
  let hit := fun i : L => if c.t/2 < c.fullDeviation y (c.labelIndex ⟨j.castSucc,(b,i)⟩) then
      (g:ℝ) else 0
  change (∑ i : L, (g:ℝ)*(r i*c.fullProbability y (c.labelIndex ⟨j.castSucc,(b,i)⟩))) ≤
    (∑ i : L, r i)/2 + ∑ i : L, hit i
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let u : c.labelType := ⟨j.castSucc,(b,i)⟩
  let index := c.labelIndex u
  let prob := Search.visitProbability (c.fullPath u) (c.fullProbability y)
  let pass := decide (c.t/2 < c.fullDeviation y index)
  have hp : prob ∈ Icc (0:ℝ) 1 := Search.visitProbability_mem _ fun k =>
    ⟨(c.fullProbability_range y k).1.le,(c.fullProbability_range y k).2⟩
  have he : c.fullProbability y index = Search.branchProbability g pass := by
    unfold fullProbability Search.branchProbability pass
    by_cases h : c.t/2 < c.fullDeviation y index
    · simp only [decide_eq_true_eq,ite_eq_left h]
    · simp only [decide_eq_true_eq,ite_eq_right h]
      unfold smallProbability
      rw [show c.labelIndex.symm index = u from c.labelIndex.symm_apply_apply u,hgR]
      rfl
  change (g:ℝ)*(prob*c.fullProbability y index) ≤ prob/2+
    (if c.t/2 < c.fullDeviation y index then (g:ℝ) else 0)
  rw [← mul_assoc,he]
  simpa only [pass,decide_eq_true_eq] using Search.conditional_child_cost hg hp pass

end TreeSearchParameters
end
end V8.RealModel

