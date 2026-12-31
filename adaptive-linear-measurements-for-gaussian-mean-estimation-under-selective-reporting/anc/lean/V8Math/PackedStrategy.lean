import V8Math.PackedCalendar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m : ℕ}

theorem packed_unpack_meas {S : Type} [MeasurableSpace S] (d : LinearPlan (Fin N) (Fin m) S)
    (b : Bool) :
    Measurable (fun z : S × (Fin m → ℝ) => unpackRows b (d.mask z.1) z.2) := by
  have hm : Measurable (fun z : S × (Fin m → ℝ) => (d.mask z.1,z.2)) :=
    (d.mask_meas.comp measurable_fst).prodMk measurable_snd
  simpa only [Function.comp_def] using! (unpackRows_meas b).comp hm

def packedStrategy (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space) :
    QueryStrategy N m where
  seed := seed
  policy := d.packed
  decode := fun z =>
    d.decode (z.1,unpackRows true (d.mask z.1) z.2,unpackRows false (d.mask z.1) z.2)
  meas := d.mdecode.comp (measurable_fst.prodMk
    ((packed_unpack_meas d true).prodMk (packed_unpack_meas d false)))

theorem packedStrategy_fits (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space) :
    (packedStrategy seed d).Fits 2 := ⟨d.packedCalendar⟩

theorem packedStrategy_subsets (seed : QuerySeed) {d : LinearPlan (Fin N) (Fin m) seed.space}
    (hd : SubsetPlan d) : (packedStrategy seed d).Subsets := by
  intro z j i
  change seed.space × (Fin m → ℝ) at z
  obtain ⟨k,hk⟩ := (slotPerm (d.mask z.1)).surjective j
  subst j
  change d.packed.rows z _ i = 0 ∨ d.packed.rows z _ i = 1
  rw [d.packed_coordinate]
  split
  · exact (hd z.1 0 k i).1
  · exact (hd z.1 _ k i).2

theorem packedStrategy_output (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space) :
    (packedStrategy seed d).output = planOutput d := by
  funext z
  change seed.space × (Fin N → ℝ) at z
  change clipLocation (d.decode (z.1,unpackRows true (d.mask z.1) (d.packed.record z),
    unpackRows false (d.mask z.1) (d.packed.record z))) = _
  rw [d.packed_pilot,d.packed_next]
  rfl

theorem packedStrategy_risk (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space) (ε : ℝ) :
    (packedStrategy seed d).risk ε = sSup (planLosses seed d ε) := by
  simp only [QueryStrategy.risk,QueryStrategy.losses,QueryStrategy.loss_input,
    planLosses,packedStrategy_output seed d]
  rfl

end
end V8.RealModel
