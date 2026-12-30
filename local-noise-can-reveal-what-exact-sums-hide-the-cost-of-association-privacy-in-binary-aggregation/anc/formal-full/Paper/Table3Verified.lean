import Paper.Table3Finishing
import Paper.Table3Certified4
import Paper.Table3Certified8
import Paper.Table3Certified16
import Paper.Table3Certified32
import Paper.Table3Certified64

set_option autoImplicit false

namespace Paper

def ExactTable3Verified (i : Fin 5) : Prop :=
  let r := exactTable3 i
  (∃ q : MaskLaw r.columns,
    PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => 6 / (r.columns : ℝ)) ∧
    (∀ u, q.density u ∈ Set.Icc (1 / 7 : ℝ) 7) ∧
    (∀ I : Finset (Fin r.columns), I.card ≤ r.order → q.moment I = (6 / (r.columns : ℝ))^I.card) ∧
    Dfb q r.users ≤ ((2 : ℝ) ^ r.feedbackBits)⁻¹ ∧
    jointRisk r.users q.channel ≤ (r.maskUpper : ℝ) ∧
    coordinateRisk r.users q.channel ≤ (r.maskUpper : ℝ)) ∧
  ∀ (Q : Channel r.columns) (μ : Fin r.columns → ℝ), Calibrated Q μ → PureLDP Q 4 →
    D Q r.users = 0 → (r.exactLower : ℝ) ≤ jointRisk r.users Q

theorem exactTable3_row_of_repair (i : Fin 5) {A D : ℕ} {corrections : List (ℕ × ℤ)}
    (hrepair : Table3Repair (exactTable3 i).columns (exactTable3 i).order A D corrections)
    (hres : (A : ℝ) / D ≤ exactTable3_residualBound i)
    (hbox : table3NodeBoundsCheck (exactTable3 i).columns (exactTable3 i).order corrections = true) :
    ExactTable3Verified i := by
  let r := exactTable3 i
  obtain ⟨q, hPriv, hCal, hDensity, hMom, hL2⟩ := hrepair
  have hT : 0 < r.columns := by fin_cases i <;> decide
  have hb (u : Row r.columns) : q.density u ∈ Set.Icc (1 / 7 : ℝ) 7 := by
    rw [hDensity]
    exact table3CorrectedDensity_bounds hT hbox _
  have hμ (t : Fin r.columns) : 0 ≤ 6 / (r.columns : ℝ) ∧ 6 / (r.columns : ℝ) ≤ 1 := by
    fin_cases i <;> norm_num [r, exactTable3]
  obtain ⟨_, _, hFb, hJ, hC⟩ :=
    exactTable3_witness_of_layer_certificate i q hPriv (fun u => (hb u).1) hMom hμ
      ((hL2 hμ).trans hres)
  exact ⟨⟨q, hPriv, hCal, hb, hMom, hFb, hJ, hC⟩, fun Q μ hCal hPriv hD =>
    exactTable3_D_zero_joint_lower i hCal hPriv hD⟩

theorem exactTable3_row4_verified : ExactTable3Verified (0 : Fin 5) := by
  apply exactTable3_row_of_repair (0 : Fin 5) table3H4_mask _ table3H4_bounds_check
  norm_num [exactTable3_residualBound, Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem exactTable3_row8_verified : ExactTable3Verified (1 : Fin 5) := by
  apply exactTable3_row_of_repair (1 : Fin 5) table3H8_mask _ table3H8_bounds_check
  norm_num [exactTable3_residualBound, Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem exactTable3_row16_verified : ExactTable3Verified (2 : Fin 5) := by
  apply exactTable3_row_of_repair (2 : Fin 5) table3H16_mask _ table3H16_bounds_check
  norm_num [exactTable3_residualBound, Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem exactTable3_row32_verified : ExactTable3Verified (3 : Fin 5) := by
  apply exactTable3_row_of_repair (3 : Fin 5) table3H32_mask _ table3H32_bounds_check
  norm_num [exactTable3_residualBound, Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem exactTable3_row64_verified : ExactTable3Verified (4 : Fin 5) := by
  apply exactTable3_row_of_repair (4 : Fin 5) table3H64_mask _ table3H64_bounds_check
  norm_num [exactTable3_residualBound, Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem exactTable3_verified (i : Fin 5) : ExactTable3Verified i := by
  fin_cases i
  · exact exactTable3_row4_verified
  · exact exactTable3_row8_verified
  · exact exactTable3_row16_verified
  · exact exactTable3_row32_verified
  · exact exactTable3_row64_verified

end Paper
