import V8Math.CalendarPlan
import V8Math.PackedStrategy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m : ℕ}

theorem QueryStrategy.calendar_answers (q : QueryStrategy N m) (c : BatchCalendar q.policy 2)
    (w : q.seed.space × (Fin N → ℝ)) :
    pilotAnswers (q.calendarPlan c) w + secondAnswers (q.calendarPlan c) w =
      q.policy.record w := by
  funext i
  rw [Pi.add_apply,q.calendar_pilot c]
  change _ + rowRead (if i.val < q.firstCount c w.1 then 0 else
    q.policy.rows (w.1,pilotAnswers (q.calendarPlan c) w) i) w.2 = _
  rw [q.calendar_rows c]
  split
  · simp [rowRead]
  · rw [zero_add,q.policy.record_eq]

theorem QueryStrategy.calendar_output (q : QueryStrategy N m) (c : BatchCalendar q.policy 2) :
    planOutput (q.calendarPlan c) = q.output := by
  funext w
  change clipLocation (q.decode (w.1,pilotAnswers (q.calendarPlan c) w+
    secondAnswers (q.calendarPlan c) w)) = _
  rw [q.calendar_answers c]
  rfl

theorem batch_two (N m : ℕ) (ε : ℝ) :
    batchMinimax N m 2 ε = twoBatchMinimax N m ε := by
  have hs : strategyRisks (N := N) (m := m) (fun q => q.Fits 2) ε =
      planRisks (noConstraint (I := Fin N) (K := Fin m)) true ε := by
    ext v
    constructor
    · rintro ⟨q,⟨c⟩,rfl⟩
      refine ⟨q.seed,q.calendarPlan c,⟨fun _ => trivial,by simp⟩,?_⟩
      simp only [QueryStrategy.risk,QueryStrategy.losses,QueryStrategy.loss_input,
        planLosses,q.calendar_output c]
    · rintro ⟨seed,d,_,rfl⟩
      exact ⟨packedStrategy seed d,packedStrategy_fits seed d,(packedStrategy_risk seed d ε).symm⟩
  exact congrArg sInf hs

theorem subset_two_le (seed : QuerySeed) (d : LinearPlan (Fin N) (Fin m) seed.space)
    (hd : SubsetPlan d) (ε : ℝ) : subsetMinimax N m 2 ε ≤ sSup (planLosses seed d ε) :=
  (subset_le (packedStrategy_fits seed d) (packedStrategy_subsets seed hd) ε).trans_eq
    (packedStrategy_risk seed d ε)

end
end V8.RealModel
