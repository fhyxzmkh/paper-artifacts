import V8Math.PackedSlots
import V8Math.SubsetAccess

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

variable {N m : ℕ} {S : Type} [MeasurableSpace S]

namespace LinearPlan

variable (d : LinearPlan (Fin N) (Fin m) S)

def mask (s : S) (i : Fin m) : Bool := if d.first s i = 0 then false else true

theorem mask_meas : Measurable d.mask := by
  apply Measurable.of_eval
  intro i
  have hm : Measurable (fun s => d.first s i) := Measurable.of_eval (d.mfirst i)
  exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const measurable_const

theorem mask_first {s : S} {i : Fin m} (h : d.mask s i ≠ true) : d.first s i = 0 := by
  unfold mask at h
  split at h
  · assumption
  · contradiction

theorem mask_next {s : S} {i : Fin m} (h : d.mask s i = true) (a : Fin m → ℝ) :
    d.next (s,a) i = 0 := by
  rcases d.budget s i with hi|hi
  · simp [mask,hi] at h
  · exact hi a

def packedRow (a : SlotMask m) (z : S × (Fin m → ℝ)) (i : Fin m) :=
  if i.val < slotCount a then d.first z.1 ((slotPerm a).symm i)
  else d.next (z.1,unpackRows true a z.2) ((slotPerm a).symm i)

theorem packedRow_meas (a : SlotMask m) : Measurable (d.packedRow a) := by
  have mu : Measurable (fun z : S × (Fin m → ℝ) => unpackRows true a z.2) :=
    (unpackRows_meas true).comp (measurable_const.prodMk measurable_snd)
  apply Measurable.of_eval
  intro i
  unfold packedRow
  by_cases hi : i.val < slotCount a
  · simp only [ite_eq_left hi]
    exact (Measurable.of_eval (d.mfirst _)).comp measurable_fst
  · simp only [ite_eq_right hi]
    exact (Measurable.of_eval (d.mnext _)).comp (measurable_fst.prodMk mu)

theorem packed_prior (a : SlotMask m) (s : S) (y z : Fin m → ℝ) (i : Fin m)
    (h : ∀ j < i, y j = z j) : d.packedRow a (s,y) i = d.packedRow a (s,z) i := by
  unfold packedRow
  split
  · rfl
  · rename_i hi
    rw [unpackRows_prior a y z (fun j hj => h j (show j.val < i.val from lt_of_lt_of_le hj (le_of_not_gt hi)))]

def packed : LinearPolicy (Fin N) m S where
  rows := fun z => d.packedRow (d.mask z.1) z
  measurable := by
    have hm : Measurable (fun p : SlotMask m × (S × (Fin m → ℝ)) => d.packedRow p.1 p.2) :=
      measurable_from_prod_countable_right (fun a => d.packedRow_meas a)
    have hx : Measurable (fun z : S × (Fin m → ℝ) => (d.mask z.1,z)) :=
      (d.mask_meas.comp measurable_fst).prodMk measurable_id'
    simpa only [Function.comp_def] using! hm.comp hx
  prior := fun s => d.packed_prior (d.mask s) s

theorem packed_coordinate (z : S × (Fin m → ℝ)) (i : Fin m) :
    d.packed.rows z (slotPerm (d.mask z.1) i) =
    if d.mask z.1 i = true then d.first z.1 i else d.next (z.1,unpackRows true (d.mask z.1) z.2) i := by
  simp only [packed,packedRow,slotPerm_lt,Equiv.symm_apply_apply]

end LinearPlan

end
end V8.RealModel
