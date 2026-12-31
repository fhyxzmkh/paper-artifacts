import V8Math.BatchReplayPacking
import V8Math.TreeForestIndex
import V8Math.TreeBudgetScale
import V8Math.OrderSample

open MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section

structure TreeSearchParameters where
  searchCount : ℕ
  pilotCount : ℕ
  feedback : ℕ
  t : ℝ
  divisor : ℝ
  selectCount : ℕ

namespace TreeSearchParameters

abbrev gamma : ℝ := 1/4096

variable (c : TreeSearchParameters)

abbrev totalReports := c.searchCount+c.pilotCount
abbrev blockPower := treeInitialPower c.feedback c.t c.divisor
abbrev blockSize := (2:ℕ)^c.blockPower
abbrev blocks := c.searchCount/c.blockSize
abbrev remainder := c.searchCount%c.blockSize
abbrev budget := treeQueryLimit c.searchCount c.blockPower
abbrev levelNode (j : ℕ) := TreeForestNode c.t gamma c.blockPower c.blocks j
abbrev labelType := (j : Fin (c.feedback+1)) × c.levelNode j.val
abbrev labelCount := Fintype.card c.labelType
abbrev seedPoint := Reports c.labelCount
abbrev metadataType := Fin c.labelCount → ℕ × ℝ

/-- A separate uniform coordinate is supplied for every potential node. -/
def seed : QuerySeed where
  space := c.seedPoint
  measurableSpace := inferInstance
  law := uniformSample c.labelCount
  prob := inferInstance

def labelIndex : c.labelType ≃ Fin c.labelCount := Fintype.equivFin _

def parentLabel (u : c.labelType) (hu : 0 < u.1.val) : c.labelType := by
  let j : Fin (c.feedback+1) := ⟨u.1.val-1,(Nat.sub_le _ _).trans_lt u.1.isLt⟩
  have h : j.val+1 = u.1.val := Nat.sub_add_cancel hu
  refine ⟨j,treeForestParent c.t gamma c.blockPower c.blocks j.val ?_⟩
  rw [h]
  exact u.2

def searchEmbedding : Fin c.searchCount ↪ Fin c.totalReports :=
  Fin.castLEEmb (Nat.le_add_right _ _)

def completeEmbedding : TreeForestLeaf c.blockPower c.blocks ↪ Fin c.totalReports :=
  (treeCompleteBlockEmbedding c.searchCount c.blockPower).trans c.searchEmbedding

def remainderEmbedding : Fin c.remainder ↪ Fin c.totalReports :=
  (treeRemainderEmbedding c.searchCount c.blockPower).trans c.searchEmbedding

/-- The pilot uses only the additional reports, after every search coordinate. -/
def pilotRow (i : Fin c.totalReports) : ℝ := if c.searchCount ≤ i.val then 1 else 0

theorem pilotRow_read (y : Reports c.totalReports) :
    rowRead c.pilotRow y = ∑ i : Fin c.pilotCount, y (Fin.natAdd c.searchCount i) := by
  unfold rowRead
  rw [Fin.sum_univ_add]
  have hleft : (∑ i : Fin c.searchCount,
      c.pilotRow (Fin.castAdd c.pilotCount i) * y (Fin.castAdd c.pilotCount i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [pilotRow,Fin.val_castAdd,ite_eq_right i.isLt.not_ge,zero_mul]
  have hright : (∑ i : Fin c.pilotCount,
      c.pilotRow (Fin.natAdd c.searchCount i) * y (Fin.natAdd c.searchCount i)) =
      ∑ i : Fin c.pilotCount, y (Fin.natAdd c.searchCount i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [pilotRow,Fin.val_natAdd,ite_eq_left (Nat.le_add_right _ _),one_mul]
  rw [hleft,hright,zero_add]

theorem rootNodes_eq : treeLevelNodes c.t gamma c.blockPower 0 = 1 := by
  simp [treeLevelNodes,treePowerAt]

def rootNode (i : Fin c.blocks) : c.levelNode 0 :=
  (i,⟨0,by rw [c.rootNodes_eq]; decide⟩)

def rootRow (i : Fin c.blocks) : Fin c.totalReports → ℝ :=
  treeForestRow c.completeEmbedding (c.rootNode i)

abbrev firstCount := 1+c.blocks+c.remainder

theorem firstCount_fits : c.firstCount ≤ c.budget := treeFirstBatch_fits c.searchCount c.blockPower

theorem budget_pos : 0 < c.budget := (by change 0 < 1+c.blocks+c.remainder; omega : 0 < c.firstCount).trans_le c.firstCount_fits

def pilotSlot : Fin c.budget := ⟨0,c.budget_pos⟩

def rootSlot (i : Fin c.blocks) : Fin c.budget :=
  ⟨1+i.val,(show 1+i.val < c.firstCount by change 1+i.val < 1+c.blocks+c.remainder; have h := i.isLt; omega).trans_le c.firstCount_fits⟩

def remainderSlot (i : Fin c.remainder) : Fin c.budget :=
  ⟨1+c.blocks+i.val,(show 1+c.blocks+i.val < c.firstCount by
    change 1+c.blocks+i.val < 1+c.blocks+c.remainder
    exact Nat.add_lt_add_left i.isLt _).trans_le c.firstCount_fits⟩

def firstRows (i : Fin c.budget) : Fin c.totalReports → ℝ :=
  if h0 : i.val = 0 then c.pilotRow
  else if hb : i.val < 1+c.blocks then c.rootRow ⟨i.val-1,by omega⟩
  else if hr : i.val < c.firstCount then
    unitRow (c.remainderEmbedding ⟨i.val-(1+c.blocks),by change i.val < 1+c.blocks+c.remainder at hr; omega⟩)
  else 0

theorem firstRows_pilot : c.firstRows c.pilotSlot = c.pilotRow := by
  unfold firstRows
  rw [dite_eq_left (show (c.pilotSlot).val = 0 from rfl)]

theorem firstRows_root (i : Fin c.blocks) : c.firstRows (c.rootSlot i) = c.rootRow i := by
  have h0 : (c.rootSlot i).val ≠ 0 := by change 1+i.val ≠ 0; omega
  have hb : (c.rootSlot i).val < 1+c.blocks := Nat.add_lt_add_left i.isLt 1
  rw [firstRows,dite_eq_right h0,dite_eq_left hb]
  congr 1
  apply Fin.ext
  change 1+i.val-1 = i.val
  omega

theorem firstRows_remainder (i : Fin c.remainder) :
    c.firstRows (c.remainderSlot i) = unitRow (c.remainderEmbedding i) := by
  have h0 : (c.remainderSlot i).val ≠ 0 := by change 1+c.blocks+i.val ≠ 0; omega
  have hb : ¬(c.remainderSlot i).val < 1+c.blocks := by
    change ¬1+c.blocks+i.val < 1+c.blocks
    omega
  have hr : (c.remainderSlot i).val < c.firstCount := Nat.add_lt_add_left i.isLt (1+c.blocks)
  rw [firstRows,dite_eq_right h0,dite_eq_right hb,dite_eq_left hr]
  congr 2
  apply Fin.ext
  change 1+c.blocks+i.val-(1+c.blocks) = i.val
  omega

theorem firstRows_subsets (i : Fin c.budget) (x : Fin c.totalReports) :
    c.firstRows i x = 0 ∨ c.firstRows i x = 1 := by
  unfold firstRows
  split
  · unfold pilotRow
    split <;> simp
  · split
    · exact treeForestRow_legal _ _ _
    · split
      · unfold unitRow
        split <;> simp
      · simp

def emptyMetadata : c.metadataType := fun _ => (c.budget,0)

/-- Each label stores its physical answer slot and inverse inclusion weight. -/
def firstMetadata : c.metadataType :=
  fun i =>
    let u := c.labelIndex.symm i
    if u.1.val = 0 then (1+u.2.1.val,1) else (c.budget,0)

theorem firstMetadata_root (i : Fin c.blocks) :
    c.firstMetadata (c.labelIndex ⟨0,c.rootNode i⟩) = ((c.rootSlot i).val,1) := by
  unfold firstMetadata
  rw [Equiv.symm_apply_apply]
  rfl

def firstProposal : BatchReplay.Proposal (Fin c.totalReports) c.metadataType c.budget :=
  (c.firstCount,c.firstRows,c.firstMetadata)

def answerAt (slot : ℕ) (y : BatchReplay.Answers c.budget) : ℝ :=
  if h : slot < c.budget then y ⟨slot,h⟩ else 0

theorem answerAt_meas :
    Measurable (fun p : ℕ × BatchReplay.Answers c.budget => c.answerAt p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro i
  by_cases hi : i < c.budget
  · simpa only [answerAt,dite_eq_left hi] using (measurable_pi_apply (⟨i,hi⟩ : Fin c.budget))
  · simpa only [answerAt,dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : BatchReplay.Answers c.budget => (0:ℝ)))

def pilotMean (y : BatchReplay.Answers c.budget) : ℝ := y c.pilotSlot/c.pilotCount

theorem pilotMean_meas : Measurable c.pilotMean :=
  (measurable_pi_apply c.pilotSlot).div_const _

end TreeSearchParameters
end
end V8.RealModel

