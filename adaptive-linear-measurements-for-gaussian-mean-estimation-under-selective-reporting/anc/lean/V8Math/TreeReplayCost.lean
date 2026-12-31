import V8Math.TreeReplayFullPath

open MeasureTheory Set BigOperators
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

/-- Full-data visit indicators for a single batch of the uncapped experiment. -/
def idealMask (j : ℕ) (w : c.actualInput) : SlotMask c.labelCount :=
  fun i => if j ≤ c.depth ∧ (c.labelIndex.symm i).1.val = j ∧ 0 < j then
    if c.fullWeight w (c.labelIndex.symm i) ≠ 0 then true else false
  else false

def idealBatchCost (w : c.actualInput) (j : ℕ) : ℕ :=
  if j = 0 then c.firstCount else slotCount (c.idealMask j w)

def idealSpent (w : c.actualInput) : ℕ → ℕ
  | 0 => 0
  | j+1 => idealSpent w j+c.idealBatchCost w j

theorem idealSpent_mono (w : c.actualInput) : Monotone (c.idealSpent w) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

def blockLevelCost (w : c.actualInput) (b : Fin c.blocks) (j : Fin (c.feedback+1)) : ℕ :=
  if j.val ≤ c.depth then
    ∑ i : Fin (treeLevelNodes c.t gamma c.blockPower j.val),
      if c.fullWeight w ⟨j,(b,i)⟩ ≠ 0 then 1 else 0
  else 0

def blockCost (w : c.actualInput) (b : Fin c.blocks) : ℕ :=
  ∑ j : Fin (c.feedback+1), c.blockLevelCost w b j

theorem blockLevelCost_root (w : c.actualInput) (b : Fin c.blocks) :
    c.blockLevelCost w b 0 = 1 := by
  unfold blockLevelCost
  rw [ite_eq_left (show (0 : Fin (c.feedback+1)).val ≤ c.depth from Nat.zero_le c.depth)]
  have hroot (i : Fin (treeLevelNodes c.t gamma c.blockPower 0)) :
      c.fullWeight w ⟨(0:Fin (c.feedback+1)),(b,i)⟩ = 1 := c.fullWeight_root w _ rfl
  change (∑ i : Fin (treeLevelNodes c.t gamma c.blockPower 0),
    if c.fullWeight w ⟨(0:Fin (c.feedback+1)),(b,i)⟩ ≠ 0 then 1 else 0) = 1
  simp only [hroot,ite_eq_left (one_ne_zero : (1:ℝ) ≠ 0),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  exact c.rootNodes_eq

theorem idealBatchCost_children (w : c.actualInput) (j : Fin (c.feedback+1)) (hj : 0 < j.val) :
    c.idealBatchCost w j.val = ∑ b : Fin c.blocks, c.blockLevelCost w b j := by
  rw [idealBatchCost,ite_eq_right hj.ne']
  have hfi : slotCount (c.idealMask j.val w) =
      ∑ i : Fin c.labelCount, if c.idealMask j.val w i = true then 1 else 0 := by
    classical
    unfold slotCount
    rw [Fintype.card_subtype]
    simp only [Finset.card_filter]
  rw [hfi,← Equiv.sum_comp c.labelIndex,Fintype.sum_sigma]
  let a : (j : Fin (c.feedback+1)) → c.levelNode j.val → ℕ :=
    fun d u => if c.idealMask j.val w (c.labelIndex ⟨d,u⟩) = true then 1 else 0
  change (∑ d : Fin (c.feedback+1), ∑ u : c.levelNode d.val, a d u) = _
  rw [Finset.sum_eq_single j]
  · unfold a
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hd : j.val ≤ c.depth
    · rw [blockLevelCost,ite_eq_left hd]
      apply Finset.sum_congr rfl
      intro i _
      unfold idealMask
      rw [Equiv.symm_apply_apply]
      have hguard : j.val ≤ c.depth ∧ (⟨j,(b,i)⟩ : c.labelType).1.val = j.val ∧ 0 < j.val :=
        ⟨hd,rfl,hj⟩
      rw [ite_eq_left hguard]
      split <;> simp
    · rw [blockLevelCost,ite_eq_right hd]
      apply Finset.sum_eq_zero
      intro i _
      unfold idealMask
      rw [Equiv.symm_apply_apply,ite_eq_right (fun h : j.val ≤ c.depth ∧ _ => hd h.1)]
      rfl
  · intro d _ hne
    apply Finset.sum_eq_zero
    intro u _
    unfold a idealMask
    rw [Equiv.symm_apply_apply,ite_eq_right (fun h : j.val ≤ c.depth ∧ d.val = j.val ∧ 0 < j.val =>
      hne (Fin.ext h.2.1))]
    rfl
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem idealSpent_total (w : c.actualInput) :
    c.idealSpent w (c.feedback+1) = 1+c.remainder+∑ b : Fin c.blocks, c.blockCost w b := by
  have hs (j : ℕ) : c.idealSpent w j = ∑ d ∈ Finset.range j, c.idealBatchCost w d := by
    induction j with
    | zero => simp [idealSpent]
    | succ j ih => rw [idealSpent,Finset.sum_range_succ,ih]
  rw [hs,← Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_univ_succ]
  have hsum : (∑ d : Fin c.feedback, c.idealBatchCost w d.succ.val) =
      ∑ b : Fin c.blocks, ∑ d : Fin c.feedback, c.blockLevelCost w b d.succ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun d _ => c.idealBatchCost_children w d.succ (Nat.succ_pos d.val))
  rw [hsum]
  have hb : (∑ b : Fin c.blocks, c.blockCost w b) =
      c.blocks + ∑ b : Fin c.blocks, ∑ d : Fin c.feedback, c.blockLevelCost w b d.succ := by
    simp only [blockCost,Fin.sum_univ_succ,c.blockLevelCost_root,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [hb]
  change c.idealBatchCost w 0 + _ = _
  rw [idealBatchCost,ite_eq_left rfl]
  unfold firstCount
  omega

end TreeSearchParameters
end
end V8.RealModel

