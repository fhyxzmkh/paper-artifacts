import V8Math.QueryStrategy

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 440000

namespace V8.RealModel
noncomputable section
namespace LinearPolicy

variable {S I : Type} [MeasurableSpace S] [Fintype I] {m M : ℕ}

def queryPrefix (h : m ≤ M) (z : S × (Fin M → ℝ)) : S × (Fin m → ℝ) :=
  (z.1,fun i => z.2 (Fin.castLEEmb h i))

theorem queryPrefix_meas (h : m ≤ M) : Measurable (queryPrefix (S:=S) h) :=
  measurable_fst.prodMk (Measurable.of_eval (fun i => (measurable_pi_apply (Fin.castLEEmb h i)).comp measurable_snd))

def padQueries (d : LinearPolicy I m S) (h : m ≤ M) : LinearPolicy I M S where
  rows z j := if hj : j.val < m then d.rows (queryPrefix h z) ⟨j.val,hj⟩ else 0
  measurable := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j.val < m
    · simp only [dite_eq_left hj]
      exact (measurable_pi_apply _).comp (d.measurable.comp (queryPrefix_meas h))
    · simp only [dite_eq_right hj]
      exact measurable_const
  prior s y z j hp := by
    by_cases hj : j.val < m
    · simp only [dite_eq_left hj]
      refine d.prior s _ _ ⟨j.val,hj⟩ (fun i hi => ?_)
      exact hp (Fin.castLEEmb h i) (by exact hi)
    · simp only [dite_eq_right hj]

omit [Fintype I] in
theorem padQueries_rows (d : LinearPolicy I m S) (h : m ≤ M)
    (z : S × (Fin M → ℝ)) (j : Fin m) :
    (d.padQueries h).rows z (Fin.castLEEmb h j) = d.rows (queryPrefix h z) j := by
  have hj : (Fin.castLEEmb h j).val < m := j.isLt
  simp only [padQueries,dite_eq_left hj]
  rfl

theorem padQueries_run (d : LinearPolicy I m S) (h : m ≤ M) (k : ℕ)
    (u : S × (I → ℝ)) :
    (fun j : Fin m => (d.padQueries h).run k u (Fin.castLEEmb h j)) = d.run k u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    simp only [run]
    rw [padQueries_rows]
    change (if j.val = k then rowRead (d.rows (u.1,fun i => (d.padQueries h).run k u
      (Fin.castLEEmb h i)) j) u.2 else (d.padQueries h).run k u (Fin.castLEEmb h j)) = _
    rw [ih,congrFun ih j]

theorem padQueries_record (d : LinearPolicy I m S) (h : m ≤ M) (u : S × (I → ℝ)) :
    (fun j : Fin m => (d.padQueries h).record u (Fin.castLEEmb h j)) = d.record u := by
  funext j
  exact (congrFun (d.padQueries_run h M u) j).trans (d.stable u j j.isLt h)

end LinearPolicy

namespace BatchCalendar

variable {I S : Type} [MeasurableSpace S] [Fintype I] {m M r : ℕ} {d : LinearPolicy I m S}

def padQueries (c : BatchCalendar d r) (h : m ≤ M) : BatchCalendar (d.padQueries h) r where
  count j z := c.count j (LinearPolicy.queryPrefix h z)
  meas j := (c.meas j).comp (LinearPolicy.queryPrefix_meas h)
  start z := c.start _
  bounded j z := (c.bounded _ _).trans h
  grows j z := c.grows _ _
  before j a y z hp := by
    have hh (i : Fin m) (hi : i.val < c.count j (LinearPolicy.queryPrefix h (a,y))) :
        (LinearPolicy.queryPrefix h (a,z)).2 i = (LinearPolicy.queryPrefix h (a,y)).2 i :=
      hp (Fin.castLEEmb h i) (by exact hi)
    obtain ⟨hm,hr⟩ := c.before j a _ _ hh
    refine ⟨hm,fun i hi => ?_⟩
    have hi' : i.val < m := hi.trans_le (c.bounded _ _)
    have e : Fin.castLEEmb h (⟨i.val,hi'⟩ : Fin m) = i := Fin.ext rfl
    rw [← e,LinearPolicy.padQueries_rows,LinearPolicy.padQueries_rows]
    exact hr ⟨i.val,hi'⟩ hi
  done z j hj := by
    by_cases ht : j.val < m
    · have e : Fin.castLEEmb h (⟨j.val,ht⟩ : Fin m) = j := Fin.ext rfl
      rw [← e,LinearPolicy.padQueries_rows]
      exact c.done _ ⟨j.val,ht⟩ hj
    · simp only [LinearPolicy.padQueries,dite_eq_right ht]

end BatchCalendar

namespace QueryStrategy

variable {N m M r : ℕ}

def padQueries (q : QueryStrategy N m) (h : m ≤ M) : QueryStrategy N M :=
  { seed := q.seed
    policy := q.policy.padQueries h
    decode := q.decode ∘ LinearPolicy.queryPrefix h
    meas := q.meas.comp (LinearPolicy.queryPrefix_meas h) }

theorem padQueries_fits {q : QueryStrategy N m} (hq : q.Fits r) (h : m ≤ M) :
    (q.padQueries h).Fits r := hq.map fun c => c.padQueries h

theorem padQueries_subsets {q : QueryStrategy N m} (hq : q.Subsets) (h : m ≤ M) :
    (q.padQueries h).Subsets := by
  intro z j i
  change q.seed.space × (Fin M → ℝ) at z
  by_cases hj : j.val < m
  · have e : Fin.castLEEmb h (⟨j.val,hj⟩ : Fin m) = j := Fin.ext rfl
    change (q.policy.padQueries h).rows z j i = 0 ∨ (q.policy.padQueries h).rows z j i = 1
    rw [← e,LinearPolicy.padQueries_rows]
    exact hq _ _ _
  · exact Or.inl (by simp [padQueries,LinearPolicy.padQueries,hj])

theorem padQueries_output (q : QueryStrategy N m) (h : m ≤ M)
    (u : q.seed.space × (Fin N → ℝ)) : (q.padQueries h).output u = q.output u := by
  change clipLocation (q.decode (u.1,fun j => (q.policy.padQueries h).record u (Fin.castLEEmb h j))) =
    clipLocation (q.decode (u.1,q.policy.record u))
  rw [q.policy.padQueries_record h u]

theorem padQueries_loss (q : QueryStrategy N m) (h : m ≤ M) (μ : ℝ) (P : Measure ℝ) :
    (q.padQueries h).loss μ P = q.loss μ P := by
  rw [loss_input,loss_input]
  exact integral_congr_ae (ae_of_all _ (fun u =>
    congrArg (fun a : ℝ => (a-μ)^2) (q.padQueries_output h u)))

theorem padQueries_risk (q : QueryStrategy N m) (h : m ≤ M) (ε : ℝ) :
    (q.padQueries h).risk ε = q.risk ε := by
  unfold risk
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨μ,hμ,P,hP,rfl⟩
    exact ⟨μ,hμ,P,hP,q.padQueries_loss h μ P⟩
  · rintro ⟨μ,hμ,P,hP,rfl⟩
    exact ⟨μ,hμ,P,hP,(q.padQueries_loss h μ P).symm⟩

end QueryStrategy
end
end V8.RealModel

