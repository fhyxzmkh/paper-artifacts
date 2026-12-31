import V8Math.TreeReplayValid
import V8Math.SearchVisit

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 220000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

/-- The tests can be defined on the full data when analyzing the uncapped experiment. -/
def fullDeviation (y : Reports c.totalReports) (i : Fin c.labelCount) : ℝ :=
  |rowRead (c.laterRows i) y - c.nodeSize (c.labelIndex.symm i).1.val*
    ((∑ x : Fin c.pilotCount, y (Fin.natAdd c.searchCount x))/c.pilotCount)|

def fullProbability (y : Reports c.totalReports) (i : Fin c.labelCount) : ℝ :=
  if c.t/2 < c.fullDeviation y i then 1 else c.smallProbability (c.labelIndex.symm i).1.val

theorem fullProbability_range (y : Reports c.totalReports) (i : Fin c.labelCount) :
    c.fullProbability y i ∈ Ioc (0:ℝ) 1 := by
  unfold fullProbability
  split
  · exact ⟨zero_lt_one,le_rfl⟩
  · exact ⟨c.smallProbability_pos _,c.smallProbability_le_one _⟩

theorem parentLabel_level (u : c.labelType) (hu : 0 < u.1.val) :
    (c.parentLabel u hu).1.val = u.1.val-1 := rfl

theorem actualPrefix_probability (w : c.actualInput) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ c.feedback+1) (i : Fin c.labelCount)
    (hi : ((c.actualState j w).metadata i).1 < c.budget) :
    c.nodeProbability (c.labelIndex.symm i).1.val (c.actualPrefix j w) i =
      c.fullProbability w.2 i := by
  unfold nodeProbability fullProbability fullDeviation
  rw [c.actualPrefix_nodeDeviation w hj hj' _ i hi]

/-- For a recorded parent, the actual screen applies the same full-data test. -/
theorem actual_childMask_coin (w : c.actualInput) {j : ℕ} (hj : 0 < j) (hd : j ≤ c.depth)
    (u : c.labelType) (hu : u.1.val = j) (hpos : 0 < u.1.val)
    (hcoin : w.1 (c.labelIndex (c.parentLabel u hpos)) < 1) :
    let p := c.labelIndex (c.parentLabel u hpos)
    c.childMask j (c.actualPrefix j w) (c.labelIndex u) = true ↔
      ((c.actualState j w).metadata p).1 < c.budget ∧ w.1 p < c.fullProbability w.2 p := by
  let p := c.labelIndex (c.parentLabel u hpos)
  have hp : (c.labelIndex.symm p).1.val = u.1.val-1 :=
    congrArg (fun x : c.labelType => x.1.val) (c.labelIndex.symm_apply_apply _)
  rw [c.childMask_true j _ u hu hpos hd]
  change (((c.actualState j w).metadata p).1 < c.budget ∧
    (c.t/2 < c.nodeDeviation (u.1.val-1) (c.actualPrefix j w) p ∨
      w.1 p < c.smallProbability (u.1.val-1))) ↔
    ((c.actualState j w).metadata p).1 < c.budget ∧ w.1 p < c.fullProbability w.2 p
  constructor
  · rintro ⟨hs,hpass⟩
    refine ⟨hs,?_⟩
    rw [← c.actualPrefix_probability w hj (hd.trans (c.depth_le.trans (Nat.le_succ _))) p hs,
      hp,nodeProbability]
    rcases hpass with h | h
    · rwa [ite_eq_left h]
    · split
      · exact hcoin
      · exact h
  · rintro ⟨hs,hpcoin⟩
    refine ⟨hs,?_⟩
    rw [← c.actualPrefix_probability w hj (hd.trans (c.depth_le.trans (Nat.le_succ _))) p hs,
      hp,nodeProbability] at hpcoin
    by_cases hpass : c.t/2 < c.nodeDeviation (u.1.val-1) (c.actualPrefix j w) p
    · exact Or.inl hpass
    · rw [ite_eq_right hpass] at hpcoin
      exact Or.inr hpcoin

def fullPath (u : c.labelType) : Finset (Fin c.labelCount) :=
  if h : 0 < u.1.val then
    insert (c.labelIndex (c.parentLabel u h)) (fullPath (c.parentLabel u h))
  else ∅
termination_by u.1.val
decreasing_by
  rw [c.parentLabel_level]
  omega

theorem fullPath_root (u : c.labelType) (hu : u.1.val = 0) : c.fullPath u = ∅ := by
  rw [fullPath,dite_eq_right (show ¬0 < u.1.val by rw [hu]; exact Nat.lt_irrefl 0)]

theorem fullPath_child (u : c.labelType) (h : 0 < u.1.val) :
    c.fullPath u = insert (c.labelIndex (c.parentLabel u h)) (c.fullPath (c.parentLabel u h)) := by
  rw [fullPath,dite_eq_left h]

theorem fullPath_levels (u : c.labelType) (i : Fin c.labelCount) (hi : i ∈ c.fullPath u) :
    (c.labelIndex.symm i).1.val < u.1.val := by
  by_cases hu : 0 < u.1.val
  · rw [c.fullPath_child u hu,Finset.mem_insert] at hi
    let p := c.parentLabel u hu
    have hp : p.1.val < u.1.val := by rw [c.parentLabel_level]; omega
    rcases hi with he | hi
    · rw [he,Equiv.symm_apply_apply]
      exact hp
    · exact (fullPath_levels p i hi).trans hp
  · rw [c.fullPath_root u (Nat.eq_zero_of_not_pos hu)] at hi
    exact (Finset.notMem_empty _ hi).elim
termination_by u.1.val
decreasing_by exact hp

def fullWeight (w : c.actualInput) (u : c.labelType) : ℝ :=
  Search.visitWeight (c.fullPath u) (c.fullProbability w.2) w.1

theorem fullWeight_root (w : c.actualInput) (u : c.labelType) (hu : u.1.val = 0) :
    c.fullWeight w u = 1 := by
  simp [fullWeight,c.fullPath_root u hu,Search.visitWeight,Search.visitEvent,Search.visitProbability]

theorem fullWeight_child (w : c.actualInput) (u : c.labelType) (hu : 0 < u.1.val) :
    let p := c.parentLabel u hu
    c.fullWeight w u = if w.1 (c.labelIndex p) < c.fullProbability w.2 (c.labelIndex p) then
      c.fullWeight w p/c.fullProbability w.2 (c.labelIndex p) else 0 := by
  let p := c.parentLabel u hu
  let idx := c.labelIndex p
  let q := c.fullProbability w.2
  change c.fullWeight w u = if w.1 idx < q idx then c.fullWeight w p/q idx else 0
  have hn : idx ∉ c.fullPath p := by
    intro h
    have hp := c.fullPath_levels p idx h
    exact (Nat.lt_irrefl p.1.val) (by simpa only [idx,Equiv.symm_apply_apply] using hp)
  have he : c.fullPath u = insert idx (c.fullPath p) := c.fullPath_child u hu
  have hv : w.1 ∈ Search.visitEvent (c.fullPath u) q ↔
      w.1 idx < q idx ∧ w.1 ∈ Search.visitEvent (c.fullPath p) q := by
    have hs : insert idx (c.fullPath p) = {idx} ∪ c.fullPath p := by
      ext i
      simp
    have hm : w.1 ∈ Search.visitEvent {idx} q ↔ w.1 idx < q idx := by
      simp only [Search.visitEvent,Set.mem_pi,Set.mem_univ,true_implies]
      constructor
      · intro h
        simpa only [Finset.mem_singleton,ite_true,Set.mem_Iio] using h idx
      · intro h i
        by_cases hi : i = idx
        · subst i
          rw [ite_eq_left (Finset.mem_singleton_self idx)]
          exact h
        · simp only [Finset.mem_singleton,ite_eq_right hi,Set.mem_univ]
    rw [he,hs,← Search.visit_event_inter,Set.mem_inter_iff,hm]
  by_cases hcoin : w.1 idx < q idx
  · rw [ite_eq_left hcoin]
    by_cases hp : w.1 ∈ Search.visitEvent (c.fullPath p) q
    · unfold fullWeight Search.visitWeight
      rw [Set.indicator_of_mem (hv.mpr ⟨hcoin,hp⟩),Set.indicator_of_mem hp]
      unfold Search.visitProbability
      rw [he,Finset.prod_insert hn,mul_inv_rev,div_eq_mul_inv]
    · unfold fullWeight Search.visitWeight
      rw [Set.indicator_of_notMem (fun hu => hp (hv.mp hu).2),Set.indicator_of_notMem hp,zero_div]
  · rw [ite_eq_right hcoin]
    unfold fullWeight Search.visitWeight
    rw [Set.indicator_of_notMem (fun hu => hcoin (hv.mp hu).1)]

end TreeSearchParameters
end
end V8.RealModel

