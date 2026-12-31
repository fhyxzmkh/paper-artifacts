import V8Math.TreeReplayAcceptance
import V8Math.TreeReplayCost

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem actual_childMask_eq_ideal (w : c.actualInput) (hcoin : ∀ i, w.1 i < 1)
    {j : ℕ} (hj : 0 < j) (hs : (c.actualState j w).stopped = false) :
    c.childMask j (c.actualPrefix j w) = c.idealMask j w := by
  funext i
  by_cases hd : j ≤ c.depth
  · let u := c.labelIndex.symm i
    by_cases hu : u.1.val = j
    · have hu0 : 0 < u.1.val := by rwa [hu]
      let p := c.parentLabel u hu0
      have hp : p.1.val = j-1 := by rw [c.parentLabel_level,hu]
      have hpred : j-1+1 = j := Nat.sub_add_cancel hj
      have hprev : (c.actualState (j-1+1) w).stopped = false := by rwa [hpred]
      have hparent := c.actualState_weight_phase w hcoin (j-1) ((Nat.sub_le _ _).trans hd) p hp hprev
      have hmatch := c.actual_childMask_coin w hj hd u hu hu0 (hcoin (c.labelIndex p))
      have hli : c.labelIndex u = i := c.labelIndex.apply_symm_apply _
      change c.childMask j (c.actualPrefix j w) (c.labelIndex u) = true ↔
        ((c.actualState j w).metadata (c.labelIndex p)).1 < c.budget ∧
          w.1 (c.labelIndex p) < c.fullProbability w.2 (c.labelIndex p) at hmatch
      rw [hli] at hmatch
      have hweight :
          c.fullWeight w u = if w.1 (c.labelIndex p) < c.fullProbability w.2 (c.labelIndex p) then
            c.fullWeight w p/c.fullProbability w.2 (c.labelIndex p) else 0 :=
        c.fullWeight_child w u hu0
      have hcondition :
          c.childMask j (c.actualPrefix j w) i = true ↔ c.fullWeight w u ≠ 0 := by
        rw [hmatch,hweight]
        by_cases hpcoin : w.1 (c.labelIndex p) < c.fullProbability w.2 (c.labelIndex p)
        · rw [hpred] at hparent
          rw [ite_eq_left hpcoin]
          exact ⟨fun h => div_ne_zero (hparent.2.mp h.1)
            (c.fullProbability_range w.2 (c.labelIndex p)).1.ne',
            fun h => ⟨hparent.2.mpr (fun hz => h (by rw [hz,zero_div])),hpcoin⟩⟩
        · rw [ite_eq_right hpcoin]
          simp [hpcoin]
      unfold idealMask
      rw [ite_eq_left ⟨hd,hu,hj⟩]
      by_cases h : c.fullWeight w u ≠ 0
      · rw [ite_eq_left h]
        exact hcondition.mpr h
      · rw [ite_eq_right h]
        exact Bool.eq_false_of_not_eq_true (fun ht => h (hcondition.mp ht))
    · have hleft : c.childMask j (c.actualPrefix j w) i = false :=
        Bool.eq_false_of_not_eq_true (fun h => hu (c.childMask_level j _ i h).1)
      rw [hleft]
      exact (ite_eq_right (fun h : j ≤ c.depth ∧ (c.labelIndex.symm i).1.val = j ∧ 0 < j =>
        hu h.2.1)).symm
  · rw [c.childMask_late j _ i (lt_of_not_ge hd)]
    exact (ite_eq_right (fun h : j ≤ c.depth ∧ (c.labelIndex.symm i).1.val = j ∧ 0 < j => hd h.1)).symm

theorem actual_used_and_open (w : c.actualInput) (hcoin : ∀ i, w.1 i < 1) (j : ℕ) :
    let u := c.actualState j w
    (u.stopped = false ↔ c.idealSpent w j ≤ c.budget) ∧
      (u.stopped = false → u.used = c.idealSpent w j) := by
  induction j with
  | zero =>
    change (false = false ↔ 0 ≤ c.budget) ∧ (false = false → 0 = 0)
    simp
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      rw [c.actual_first]
      change (false = false ↔ 0+c.idealBatchCost w 0 ≤ c.budget) ∧
        (false = false → c.firstCount = 0+c.idealBatchCost w 0)
      simp [idealBatchCost,c.firstCount_fits]
    · let u := c.actualState j w
      let next := c.actualState (j+1) w
      let mask := c.childMask j (c.actualPrefix j w)
      have hj0 : 0 < j := Nat.pos_of_ne_zero hj
      change (next.stopped = false ↔ c.idealSpent w (j+1) ≤ c.budget) ∧
        (next.stopped = false → next.used = c.idealSpent w (j+1))
      by_cases h : u.stopped = false
      · have hspent := ih.2 h
        have hmask : mask = c.idealMask j w := c.actual_childMask_eq_ideal w hcoin hj0 h
        have he : c.idealSpent w (j+1) = u.used+slotCount mask := by
          rw [idealSpent,idealBatchCost,ite_eq_right hj,← hmask,← hspent]
        by_cases hf : u.used+slotCount mask ≤ c.budget
        · rw [show next = _ from c.actual_accept w hj0 h hf,he]
          exact ⟨⟨fun _ => hf,fun _ => rfl⟩,fun _ => rfl⟩
        · have hover : c.budget <
              u.used+(c.program.proposal j w.1 (c.actualAnswers w) u).count := by
            rw [c.actual_proposal w hj0]
            exact lt_of_not_ge hf
          have hn : next = (u.used,u.rows,u.metadata,true) :=
            c.program.advance_reject j w.1 (c.actualAnswers w) u h hover
          rw [hn,he]
          simp [hf]
      · have ht := Bool.eq_true_of_not_eq_false h
        have hcap : ¬c.idealSpent w (j+1) ≤ c.budget := by
          intro hh
          exact h (ih.1.mpr ((c.idealSpent_mono w (Nat.le_succ _)).trans hh))
        rw [show next = u from c.program.advance_frozen j w.1 (c.actualAnswers w) u ht]
        simp [h,hcap]

theorem actual_abort_iff (w : c.actualInput) (hcoin : ∀ i, w.1 i < 1) :
    (c.actualState (c.feedback+1) w).stopped = true ↔ c.budget < c.idealSpent w (c.feedback+1) := by
  have h := (c.actual_used_and_open w hcoin (c.feedback+1)).1
  exact ⟨fun hi => lt_of_not_ge (fun hc => Bool.noConfusion (hi.symm.trans (h.mpr hc))),
    fun hi => Bool.eq_true_of_not_eq_false (fun hc => (not_le_of_gt hi) (h.mp hc))⟩

end TreeSearchParameters
end
end V8.RealModel

