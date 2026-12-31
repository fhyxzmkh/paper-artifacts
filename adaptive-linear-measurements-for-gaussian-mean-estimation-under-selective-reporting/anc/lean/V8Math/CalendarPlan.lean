import V8Math.BatchFixed

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m : ℕ}

namespace QueryStrategy

variable (q : QueryStrategy N m) (c : BatchCalendar q.policy 2)

def firstCount (c : BatchCalendar q.policy 2) (s : q.seed.space) := c.count 1 (s,0)

theorem firstCount_eq (s : q.seed.space) (y : Fin m → ℝ) :
    q.firstCount c s = c.count 1 (s,y) :=
  (c.before 0 s y 0 (by intro i h;rw [c.start] at h;omega)).1

theorem firstCount_meas (i : Fin m) :
    MeasurableSet {s | i.val < q.firstCount c s} :=
  measurableSet_lt measurable_const ((c.meas 1).comp (measurable_id'.prodMk measurable_const))

def calendarPlan (c : BatchCalendar q.policy 2) :
    LinearPlan (Fin N) (Fin m) q.seed.space where
  first := fun s i => if i.val < q.firstCount c s then q.policy.rows (s,0) i else 0
  next := fun z i => if i.val < q.firstCount c z.1 then 0 else q.policy.rows z i
  decode := fun z => q.decode (z.1,z.2.1+z.2.2)
  mfirst := by
    intro i j
    simp only [ite_apply]
    exact Measurable.ite (q.firstCount_meas c i) ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (q.policy.measurable.comp
        (measurable_id'.prodMk measurable_const)))) measurable_const
  mnext := by
    intro i j
    simp only [ite_apply]
    exact Measurable.ite (measurable_fst (q.firstCount_meas c i)) measurable_const
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp q.policy.measurable))
  mdecode := q.meas.comp (measurable_fst.prodMk (measurable_snd.fst.add measurable_snd.snd))
  budget := by
    intro s i
    by_cases h : i.val < q.firstCount c s
    · exact Or.inr (fun _ => ite_eq_left h)
    · exact Or.inl (ite_eq_right h)

theorem calendar_pilot (w : q.seed.space × (Fin N → ℝ)) (i : Fin m) :
    pilotAnswers (q.calendarPlan c) w i =
      if i.val < q.firstCount c w.1 then q.policy.record w i else 0 := by
  have hh := c.before 0 w.1 (q.policy.record w) 0 (by intro j h;rw [c.start] at h;omega)
  change rowRead (if i.val < q.firstCount c w.1 then q.policy.rows (w.1,0) i else 0) w.2 = _
  split
  · rename_i hi
    rw [q.firstCount_eq c w.1 (q.policy.record w)] at hi
    rw [hh.2 i hi,q.policy.record_eq]
    rfl
  · simp [rowRead]

theorem calendar_rows (w : q.seed.space × (Fin N → ℝ)) :
    q.policy.rows (w.1,pilotAnswers (q.calendarPlan c) w) = q.policy.realized w := by
  have ht : ∀ i : Fin m, i.val < c.count 1 (w.1,q.policy.record w) →
      pilotAnswers (q.calendarPlan c) w i = q.policy.record w i := by
    intro i hi
    rw [q.calendar_pilot c,q.firstCount_eq c w.1 (q.policy.record w),ite_eq_left hi]
  obtain ⟨hc,hr⟩ := c.before 1 _ _ _ ht
  funext i
  unfold LinearPolicy.realized
  by_cases hi : i.val < c.count 2 (w.1,q.policy.record w)
  · exact hr i hi
  · rw [c.done _ i (le_of_not_gt hi),c.done _ i (hc.trans_le (le_of_not_gt hi))]

end QueryStrategy

end
end V8.RealModel
