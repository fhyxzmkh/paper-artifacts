import V8Math.BatchFixed

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {m : ℕ}

abbrev SlotMask (m : ℕ) := Fin m → Bool
abbrev slotCount (a : SlotMask m) := Fintype.card {i // a i = true}

theorem slotCount_le (a : SlotMask m) : slotCount a ≤ m := by
  simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => a i = true)

theorem slotCount_total (a : SlotMask m) :
    slotCount a+Fintype.card {i // ¬a i = true} = m := by
  rw [Fintype.card_subtype_compl (fun i => a i = true),Fintype.card_fin]
  exact Nat.add_sub_of_le (slotCount_le a)

def slotPerm (a : SlotMask m) : Fin m ≃ Fin m :=
  (Equiv.sumCompl (fun i => a i = true)).symm.trans
    ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans
      (finSumFinEquiv.trans (finCongr (slotCount_total a))))

theorem slotPerm_lt (a : SlotMask m) (i : Fin m) :
    (slotPerm a i).val < slotCount a ↔ a i = true := by
  unfold slotPerm
  simp only [Equiv.trans_apply,finCongr_apply,Fin.val_cast]
  by_cases hi : a i = true
  · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i => a i = true) hi,Equiv.sumCongr_apply,Sum.map_inl,
      finSumFinEquiv_apply_left,Fin.val_castAdd]
    exact iff_of_true (Fin.isLt _) hi
  · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i => a i = true) hi,Equiv.sumCongr_apply,Sum.map_inr,
      finSumFinEquiv_apply_right,Fin.val_natAdd]
    exact iff_of_false (not_lt.mpr (Nat.le_add_right _ _)) hi

def unpackRows (b : Bool) (a : SlotMask m) (y : Fin m → ℝ) (i : Fin m) :=
  if a i = b then y (slotPerm a i) else 0

theorem unpackRows_meas (b : Bool) :
    Measurable (fun p : SlotMask m × (Fin m → ℝ) => unpackRows b p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro a
  apply Measurable.of_eval
  intro i
  unfold unpackRows
  by_cases hi : a i = b
  · simp only [ite_eq_left hi];exact measurable_pi_apply _
  · simp only [ite_eq_right hi];exact measurable_const

theorem unpackRows_prior (a : SlotMask m) (y z : Fin m → ℝ)
    (h : ∀ k : Fin m, k.val < slotCount a → y k = z k) :
    unpackRows true a y = unpackRows true a z := by
  funext i
  unfold unpackRows
  split
  · exact h _ ((slotPerm_lt a i).mpr (by assumption))
  · rfl

end
end V8.RealModel
