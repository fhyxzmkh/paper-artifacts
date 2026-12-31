import V8Math.BatchReplayPolicy
import V8Math.PackedSlots

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace BatchReplay

variable {I A : Type} {m k : ℕ}

/-- The selected rows occupy exactly the first slotCount positions. -/
def packedRows (m : ℕ) (mask : SlotMask k) (rows : Rows I k) (i : Fin m) : I → ℝ :=
  if hi : i.val < slotCount mask then
    rows ((slotPerm mask).symm ⟨i.val,hi.trans_le (slotCount_le mask)⟩)
  else 0

def selectedSlot (m : ℕ) (mask : SlotMask k) (hcount : slotCount mask ≤ m)
    (i : Fin k) (hi : mask i = true) : Fin m :=
  ⟨(slotPerm mask i).val,((slotPerm_lt mask i).mpr hi).trans_le hcount⟩

theorem packedRows_selectedSlot (mask : SlotMask k) (rows : Rows I k)
    (hcount : slotCount mask ≤ m) (i : Fin k) (hi : mask i = true) :
    packedRows m mask rows (selectedSlot m mask hcount i hi) = rows i := by
  have hs : (selectedSlot m mask hcount i hi).val < slotCount mask := (slotPerm_lt mask i).mpr hi
  unfold packedRows
  rw [dite_eq_left hs]
  exact congrArg rows ((slotPerm mask).symm_apply_apply i)

theorem packedRows_meas (I : Type) (m k : ℕ) :
    Measurable (fun v : SlotMask k × Rows I k => packedRows m v.1 v.2) := by
  apply measurable_from_prod_countable_right
  intro mask
  apply Measurable.of_eval
  intro i
  by_cases hi : i.val < slotCount mask
  · simpa only [packedRows,dite_eq_left hi] using
      (measurable_pi_apply ((slotPerm mask).symm ⟨i.val,hi.trans_le (slotCount_le mask)⟩) :
        Measurable (fun rows : Rows I k => rows _))
  · simpa only [packedRows,dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : Rows I k => (0 : I → ℝ)))

theorem packedRows_subsets (mask : SlotMask k) (rows : Rows I k)
    (h : ∀ i x, rows i x = 0 ∨ rows i x = 1) (i : Fin m) (x : I) :
    packedRows m mask rows i x = 0 ∨ packedRows m mask rows i x = 1 := by
  unfold packedRows
  split
  · exact h _ _
  · exact Or.inl rfl

def packedProposal (m : ℕ) (mask : SlotMask k) (rows : Rows I k) (a : A) : Proposal I A m :=
  (slotCount mask,packedRows m mask rows,a)

theorem packedProposal_meas (I A : Type) [MeasurableSpace A] (m k : ℕ) :
    Measurable (fun v : SlotMask k × Rows I k × A => packedProposal m v.1 v.2.1 v.2.2) := by
  exact ((measurable_of_countable (fun mask : SlotMask k => slotCount mask)).comp measurable_fst).prodMk
    (((packedRows_meas I m k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))

/-- Read a selected row at its packed position, shifted by the preceding accepted batch sizes. -/
def packedAnswers (used : ℕ) (mask : SlotMask k) (y : Answers m) (i : Fin k) : ℝ :=
  if hi : mask i = true ∧ used+(slotPerm mask i).val < m then y ⟨_,hi.2⟩ else 0

theorem packedAnswers_meas (m k : ℕ) :
    Measurable (fun v : (ℕ × SlotMask k) × Answers m => packedAnswers v.1.1 v.1.2 v.2) := by
  apply measurable_from_prod_countable_right
  intro u
  apply Measurable.of_eval
  intro i
  by_cases hi : u.2 i = true ∧ u.1+(slotPerm u.2 i).val < m
  · simpa only [packedAnswers,dite_eq_left hi] using
      (measurable_pi_apply (⟨u.1+(slotPerm u.2 i).val,hi.2⟩ : Fin m))
  · simpa only [packedAnswers,dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : Answers m => (0:ℝ)))

theorem packedAnswers_prefix {used : ℕ} (mask : SlotMask k) {y z : Answers m}
    (h : ∀ i : Fin m, i.val < used+slotCount mask → z i = y i) :
    packedAnswers used mask z = packedAnswers used mask y := by
  funext i
  by_cases hi : mask i = true ∧ used+(slotPerm mask i).val < m
  · simp only [packedAnswers,dite_eq_left hi]
    exact h _ (Nat.add_lt_add_left ((slotPerm_lt mask i).mpr hi.1) used)
  · simp only [packedAnswers,dite_eq_right hi]

theorem packedAnswers_selected (used : ℕ) (mask : SlotMask k) (y : Answers m)
    (hfit : used+slotCount mask ≤ m) (i : Fin k) (hi : mask i = true) :
    packedAnswers used mask y i =
      y (batchSlot used hfit ⟨(slotPerm mask i).val,(slotPerm_lt mask i).mpr hi⟩) :=
  dite_eq_left ⟨hi,(Nat.add_lt_add_left ((slotPerm_lt mask i).mpr hi) used).trans_le hfit⟩

theorem packedAnswers_unselected (used : ℕ) (mask : SlotMask k) (y : Answers m)
    (i : Fin k) (hi : mask i ≠ true) : packedAnswers used mask y i = 0 :=
  dite_eq_right (fun h => hi h.1)

namespace Program

variable {S : Type} [MeasurableSpace S] [MeasurableSpace A] [Fintype I]

theorem record_in_packed_batch (p : Program I S A m) (r j : ℕ) (hj : j < r)
    (w : S × (I → ℝ)) (mask : SlotMask k) (rows : Rows I k) :
    let z := (w.1,(p.linearPolicy r).record w)
    let u := p.replay j z
    let q := p.proposal j z.1 z.2 u
    u.stopped = false → u.used+q.count ≤ m → q.count = slotCount mask →
      q.rows = packedRows m mask rows → ∀ i,
        packedAnswers u.used mask z.2 i = if mask i = true then rowRead (rows i) w.2 else 0 := by
  intro z u q hopen hfit hcount hrows i
  by_cases hi : mask i = true
  · rw [ite_eq_left hi]
    have hiq : (slotPerm mask i).val < q.count := hcount.symm ▸ (slotPerm_lt mask i).mpr hi
    let v : Fin q.count := ⟨(slotPerm mask i).val,hiq⟩
    have hf : u.used+slotCount mask ≤ m := hcount ▸ hfit
    have he : packedAnswers u.used mask z.2 i = z.2 (batchSlot u.used hfit v) :=
      packedAnswers_selected u.used mask z.2 hf i hi
    rw [he]
    change (p.linearPolicy r).record w (batchSlot u.used hfit v) = _
    rw [p.record_in_batch r j hj w hopen hfit v,hrows]
    have hm : slotCount mask ≤ m := by omega
    have hs : localSlot u.used (batchSlot u.used hfit v) = selectedSlot m mask hm i hi := by
      apply Fin.ext
      change u.used+(slotPerm mask i).val-u.used = (slotPerm mask i).val
      omega
    rw [hs,packedRows_selectedSlot]
  · rw [ite_eq_right hi,packedAnswers_unselected _ _ _ _ hi]

end Program
end BatchReplay
end
end V8.RealModel
