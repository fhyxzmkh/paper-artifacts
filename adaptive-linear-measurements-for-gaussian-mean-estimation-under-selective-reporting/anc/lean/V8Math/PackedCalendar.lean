import V8Math.PackedPolicy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m : ℕ} {S : Type} [MeasurableSpace S]

namespace LinearPlan

variable (d : LinearPlan (Fin N) (Fin m) S)

def packedCount : ℕ → S × (Fin m → ℝ) → ℕ
  | 0, _ => 0
  | 1, z => slotCount (d.mask z.1)
  | _+2, _ => m

theorem packed_agree (s : S) (y z : Fin m → ℝ)
    (hh : ∀ i : Fin m, i.val < slotCount (d.mask s) → z i = y i) :
    d.packed.rows (s,z) = d.packed.rows (s,y) := by
  funext i
  change d.packedRow (d.mask s) (s,z) i = d.packedRow (d.mask s) (s,y) i
  simp only [packedRow,unpackRows_prior (d.mask s) z y hh]

def packedCalendar : BatchCalendar d.packed 2 where
  count := d.packedCount
  meas j := by
    match j with
    | 0 => exact measurable_const
    | 1 => exact (measurable_of_finite slotCount).comp (d.mask_meas.comp measurable_fst)
    | _+2 => exact measurable_const
  start _ := rfl
  bounded j z := by
    match j with
    | 0 => exact Nat.zero_le _
    | 1 => exact slotCount_le _
    | _+2 => exact le_rfl
  grows j z := by
    match j with
    | 0 => exact Nat.zero_le _
    | 1 => exact slotCount_le _
    | _+2 => exact le_rfl
  before j s y z h := by
    match j with
    | 0 =>
      refine ⟨rfl,?_⟩
      intro i hi
      change i.val < slotCount (d.mask s) at hi
      simp only [packed,packedRow,ite_eq_left hi]
    | 1 => exact ⟨rfl,fun i _ => congrFun (d.packed_agree s y z h) i⟩
    | j+2 =>
      have he : z = y := funext fun i => h i i.isLt
      rw [he]
      exact ⟨rfl,fun _ _ => rfl⟩
  done _ i hi := (Nat.not_le.mpr i.isLt hi).elim

theorem packed_pilot (w : S × (Fin N → ℝ)) :
    unpackRows true (d.mask w.1) (d.packed.record w) = pilotAnswers d w := by
  funext i
  rw [unpackRows,pilotAnswers]
  split
  · rename_i hi
    rw [LinearPolicy.record_eq,LinearPolicy.realized,d.packed_coordinate,ite_eq_left hi]
  · rename_i hi
    simp [d.mask_first hi,rowRead]

theorem packed_next (w : S × (Fin N → ℝ)) :
    unpackRows false (d.mask w.1) (d.packed.record w) = secondAnswers d w := by
  funext i
  rw [unpackRows,secondAnswers,nextRows]
  by_cases hi : d.mask w.1 i = true
  · simp [hi,d.mask_next hi,rowRead]
  · rw [ite_eq_left (Bool.eq_false_iff.mpr hi),LinearPolicy.record_eq,LinearPolicy.realized,
      d.packed_coordinate,ite_eq_right hi,d.packed_pilot]

end LinearPlan

end
end V8.RealModel
