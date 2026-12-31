import V8Math.TreeReplayDecoder
import V8Math.TreeReplayFullPath

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem almostEveryCoin_lt_one :
    ∀ᵐ v ∂uniformSample c.labelCount, ∀ i, v i < 1 := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂uniformCoin, x < 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with x hx
    exact (show x ∈ Ico (0:ℝ) 1 from hx).2
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin c.labelCount => uniformCoin) i).ae h

/-- Every accepted level carries exactly the weight of the uncapped visit experiment. -/
theorem actualState_weight_phase (w : c.actualInput) (hcoin : ∀ i, w.1 i < 1)
    (j : ℕ) (hj : j ≤ c.depth) (u : c.labelType) (hu : u.1.val = j)
    (hs : (c.actualState (j+1) w).stopped = false) :
    let m := (c.actualState (j+1) w).metadata (c.labelIndex u)
    m.2 = c.fullWeight w u ∧ (m.1 < c.budget ↔ c.fullWeight w u ≠ 0) := by
  induction j generalizing u with
  | zero =>
    rw [c.actual_first,c.fullWeight_root w u hu]
    change (c.firstMetadata (c.labelIndex u)).2 = 1 ∧
      ((c.firstMetadata (c.labelIndex u)).1 < c.budget ↔ (1:ℝ) ≠ 0)
    unfold firstMetadata
    rw [Equiv.symm_apply_apply,ite_eq_left hu]
    have hf : 1+u.2.1.val < c.firstCount := by
      change 1+u.2.1.val < 1+c.blocks+c.remainder
      have h := u.2.1.isLt
      omega
    exact ⟨rfl,⟨fun _ => one_ne_zero,fun _ => hf.trans_le c.firstCount_fits⟩⟩
  | succ j ih =>
    have hj0 : 0 < j+1 := Nat.succ_pos _
    have hu0 : 0 < u.1.val := hu.symm ▸ hj0
    let p := c.parentLabel u hu0
    let i := c.labelIndex u
    let v := c.actualPrefix (j+1) w
    let mask := c.childMask (j+1) v
    let prev := c.actualState (j+1) w
    have hp : p.1.val = j := by rw [c.parentLabel_level,hu,Nat.add_sub_cancel]
    have hprev := c.actualState_open_before w hs
    have hparent := ih (Nat.le_of_succ_le hj) p hp hprev
    have hf := c.actualState_open_fits w hj0 hs
    have hnext := c.actual_accept w hj0 hprev hf
    have hmask := c.actual_childMask_coin w hj0 hj u hu hu0 (hcoin (c.labelIndex p))
    have hw := c.fullWeight_child w u hu0
    change ((c.actualState (j+1+1) w).metadata i).2 = c.fullWeight w u ∧
      (((c.actualState (j+1+1) w).metadata i).1 < c.budget ↔ c.fullWeight w u ≠ 0)
    rw [hnext]
    change (c.childMetadata (j+1) v i).2 = c.fullWeight w u ∧
      ((c.childMetadata (j+1) v i).1 < c.budget ↔ c.fullWeight w u ≠ 0)
    by_cases hi : mask i = true
    · obtain ⟨hslot,hpc⟩ := hmask.mp hi
      have hpa := c.actualPrefix_probability w hj0
        (hj.trans (c.depth_le.trans (Nat.le_succ _))) (c.labelIndex p) hslot
      rw [Equiv.symm_apply_apply,c.parentLabel_level] at hpa
      rw [c.childMetadata_selected _ _ u hi hu0,hpa,hw,ite_eq_left hpc]
      have hlt : prev.used+(slotPerm mask i).val < c.budget :=
        (Nat.add_lt_add_left ((slotPerm_lt mask i).2 hi) _).trans_le hf
      refine ⟨?_,⟨fun _ => ?_,fun _ => hlt⟩⟩
      · exact congrArg (fun a : ℝ => a/c.fullProbability w.2 (c.labelIndex p)) hparent.1
      · exact div_ne_zero (hparent.2.mp hslot) (c.fullProbability_range w.2 (c.labelIndex p)).1.ne'
    · have hnone := c.actualState_metadata_future w i
        (show j+1 ≤ (c.labelIndex.symm i).1.val by rw [Equiv.symm_apply_apply,hu])
      rw [c.childMetadata_unselected _ _ _ hi]
      change (prev.metadata i).2 = c.fullWeight w u ∧
        ((prev.metadata i).1 < c.budget ↔ c.fullWeight w u ≠ 0)
      rw [hnone]
      have hz : c.fullWeight w u = 0 := by
        by_cases hpc : w.1 (c.labelIndex p) < c.fullProbability w.2 (c.labelIndex p)
        · have hn : c.fullWeight w p = 0 := by
            by_contra hn
            exact hi (hmask.mpr ⟨hparent.2.mpr hn,hpc⟩)
          rw [hw,ite_eq_left hpc,hn,zero_div]
        · rw [hw,ite_eq_right hpc]
      simp [hz]

def idealWeight (w : c.actualInput) (i : Fin c.searchCount) : ℝ :=
  match (treeReportsSplit c.searchCount c.blockPower).symm i with
  | Sum.inl leaf => c.fullWeight w (c.finalLabel leaf)
  | Sum.inr _ => 1

theorem decodedWeight_eq_ideal (w : c.actualInput) (hcoin : ∀ i, w.1 i < 1)
    (hs : (c.actualState (c.feedback+1) w).stopped = false) :
    c.decodedWeight (c.actualPrefix (c.feedback+1) w) = c.idealWeight w := by
  funext i
  unfold decodedWeight idealWeight
  split
  · rename_i leaf hleaf
    rw [hleaf]
    let u := c.finalLabel leaf
    have hu : (c.labelIndex.symm (c.labelIndex u)).1.val = c.depth := by
      rw [Equiv.symm_apply_apply]
      rfl
    change ((c.actualState (c.feedback+1) w).metadata (c.labelIndex u)).2 = c.fullWeight w u
    rw [c.actualState_metadata_earlier w (c.labelIndex u)
      (by rw [hu]; exact Nat.lt_succ_of_le c.depth_le),hu]
    exact (c.actualState_weight_phase w hcoin c.depth le_rfl u rfl
      (c.actualState_open_antitone w (Nat.succ_le_succ c.depth_le) hs)).1
  · rename_i u hu
    rw [hu]

theorem strategy_output_ideal (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (w : c.actualInput) (hcoin : ∀ i, w.1 i < 1)
    (hs : (c.actualState (c.feedback+1) w).stopped = false) :
    c.strategy.output w =
      clipLocation (Ranks.weightedTailMidpoint c.selectCount c.lowerCutoff
        (c.idealWeight w) (w.2 ∘ c.searchEmbedding)) := by
  rw [c.strategy_output_complete ht hD w hs,c.decodedWeight_eq_ideal w hcoin hs]

end TreeSearchParameters
end
end V8.RealModel

