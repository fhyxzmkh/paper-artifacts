import V8Math.BatchMinimax

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m : ℕ}

def constantPlan (q : QueryStrategy N m) : LinearPlan (Fin N) (Fin m) q.seed.space where
  first := fun s => q.policy.realized (s,0)
  next := fun _ => 0
  decode := fun z => q.decode (z.1,z.2.1)
  mfirst := fun j i => (measurable_pi_apply i).comp ((measurable_pi_apply j).comp
    (q.policy.realized_meas.comp (measurable_id'.prodMk measurable_const)))
  mnext := fun _ _ => measurable_const
  mdecode := q.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  budget := fun _ _ => Or.inr fun _ => rfl

theorem constantPlan_allowed (q : QueryStrategy N m) :
    AllowedPlan noConstraint false (constantPlan q) := ⟨fun _ => trivial,fun _ _ _ => rfl⟩

theorem constantPlan_output (q : QueryStrategy N m) (hq : q.Fits 1) :
    planOutput (constantPlan q) = q.output := by
  obtain ⟨c⟩ := hq
  have h := BatchCalendar.inBatches (l := 0) c
  funext z
  have he : pilotAnswers (constantPlan q) z = q.policy.record z := by
    funext i
    rw [q.policy.record_eq]
    change rowRead (q.policy.realized (z.1,0) i) z.2 = _
    rw [← h.fixed z.1 z.2]
  rw [planOutput,he]
  rfl

def constantStrategy (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space) :
    QueryStrategy N m where
  seed := seed
  policy := { rows := fun z => d.first z.1
              measurable := by
                apply Measurable.of_eval
                intro j
                apply Measurable.of_eval
                exact fun i => (d.mfirst j i).comp measurable_fst
              prior := fun _ _ _ _ _ => rfl }
  decode := fun z => d.decode (z.1,z.2,0)
  meas := d.mdecode.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

theorem constantStrategy_fits (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space) :
    (constantStrategy seed d).Fits 1 :=
  ⟨BatchCalendar.fixed _ (fun _ _ => rfl)⟩

theorem constantStrategy_output (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space)
    (hd : AllowedPlan noConstraint false d) :
    (constantStrategy seed d).output = planOutput d := by
  funext z
  have he : (constantStrategy seed d).policy.record z = pilotAnswers d z := by
    funext j
    rw [LinearPolicy.record_eq]
    rfl
  have hn : secondAnswers d z = 0 := by
    funext j
    simp [secondAnswers,nextRows,hd.2 rfl z.1,rowRead]
  unfold planOutput
  rw [hn]
  change clipLocation (d.decode (z.1,(constantStrategy seed d).policy.record z,0)) = _
  rw [he]

theorem batch_fixed (N m : ℕ) (ε : ℝ) :
    batchMinimax N m 1 ε = fixedMinimax N m ε := by
  have hs : strategyRisks (N := N) (m := m) (fun q => q.Fits 1) ε =
      planRisks (noConstraint (I := Fin N) (K := Fin m)) false ε := by
    ext v
    constructor
    · rintro ⟨q,hq,rfl⟩
      refine ⟨q.seed,constantPlan q,constantPlan_allowed q,?_⟩
      simp only [QueryStrategy.risk,QueryStrategy.losses,QueryStrategy.loss_input,
        planLosses,constantPlan_output q hq]
    · rintro ⟨seed,d,hd,rfl⟩
      refine ⟨constantStrategy seed d,constantStrategy_fits _ _,?_⟩
      simp only [QueryStrategy.risk,QueryStrategy.losses,QueryStrategy.loss_input,
        planLosses,constantStrategy_output seed d hd]
      rfl
  exact congrArg sInf hs

end
end V8.RealModel
