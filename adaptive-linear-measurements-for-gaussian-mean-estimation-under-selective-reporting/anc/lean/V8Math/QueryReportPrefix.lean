import V8Math.TargetPrefix

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel
noncomputable section

def reportPrefixRow {n N : ℕ} (b : Fin n → ℝ) (i : Fin N) : ℝ :=
  if h : i.val < n then b ⟨i.val,h⟩ else 0

theorem reportPrefixRow_read {n N : ℕ} (h : n ≤ N) (b : Fin n → ℝ) (x : Fin N → ℝ) :
    rowRead (reportPrefixRow b) x = rowRead b (fun i => x (Fin.castLEEmb h i)) := by
  let e := Fin.castLEEmb h
  have hsub : Finset.univ.map e ⊆ (Finset.univ : Finset (Fin N)) := Finset.subset_univ _
  unfold rowRead
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (e i).val < n := i.isLt
    simp only [reportPrefixRow,dite_eq_left hi]
    rfl
  · intro i _ hi
    have hi' : ¬i.val < n := fun hlt => hi <| Finset.mem_map.mpr
      ⟨⟨i.val,hlt⟩,Finset.mem_univ _,Fin.ext rfl⟩
    simp [reportPrefixRow,hi']

namespace LinearPolicy

variable {S : Type} [MeasurableSpace S] {n N m : ℕ}

def reportPrefix (d : LinearPolicy (Fin n) m S) (N : ℕ) : LinearPolicy (Fin N) m S where
  rows z j := reportPrefixRow (d.rows z j)
  measurable := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    by_cases hi : i.val < n
    · simpa only [reportPrefixRow,dite_eq_left hi,Function.comp_def] using
        ((measurable_pi_apply (⟨i.val,hi⟩ : Fin n)).comp ((measurable_pi_apply j).comp d.measurable))
    · simp only [reportPrefixRow,dite_eq_right hi]
      exact measurable_const
  prior s y z j hj := congrArg (reportPrefixRow (N:=N)) (d.prior s y z j hj)

theorem reportPrefix_run (d : LinearPolicy (Fin n) m S) (h : n ≤ N) (k : ℕ)
    (s : S) (x : Fin N → ℝ) :
    (d.reportPrefix N).run k (s,x) = d.run k (s,fun i => x (Fin.castLEEmb h i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    simp only [run]
    rw [ih]
    simp only [reportPrefix,reportPrefixRow_read h]

theorem reportPrefix_record (d : LinearPolicy (Fin n) m S) (h : n ≤ N)
    (s : S) (x : Fin N → ℝ) :
    (d.reportPrefix N).record (s,x) = d.record (s,fun i => x (Fin.castLEEmb h i)) :=
  d.reportPrefix_run h m s x

end LinearPolicy

namespace BatchCalendar

variable {S : Type} [MeasurableSpace S] {n m r : ℕ} {d : LinearPolicy (Fin n) m S}

def reportPrefix (c : BatchCalendar d r) (N : ℕ) : BatchCalendar (d.reportPrefix N) r where
  count := c.count
  meas := c.meas
  start := c.start
  bounded := c.bounded
  grows := c.grows
  before j a y z hp := by
    obtain ⟨hN,hRows⟩ := c.before j a y z hp
    exact ⟨hN,fun i hi => congrArg (reportPrefixRow (N:=N)) (hRows i hi)⟩
  done z i hi := by
    change reportPrefixRow (d.rows z i) = 0
    rw [c.done z i hi]
    funext j
    simp [reportPrefixRow]

end BatchCalendar

namespace QueryStrategy

variable {n N m r : ℕ}

def reportPrefix (q : QueryStrategy n m) (N : ℕ) : QueryStrategy N m :=
  { seed := q.seed
    policy := q.policy.reportPrefix N
    decode := q.decode
    meas := q.meas }

theorem reportPrefix_fits {q : QueryStrategy n m} (h : q.Fits r) :
    (q.reportPrefix N).Fits r := h.map fun c => c.reportPrefix N

theorem reportPrefix_subsets {q : QueryStrategy n m} (h : q.Subsets) :
    (q.reportPrefix N).Subsets := by
  intro z j i
  change reportPrefixRow (q.policy.rows z j) i = 0 ∨ reportPrefixRow (q.policy.rows z j) i = 1
  by_cases hi : i.val < n
  · simpa only [reportPrefixRow,dite_eq_left hi] using h z j ⟨i.val,hi⟩
  · exact Or.inl (dite_eq_right hi)

theorem reportPrefix_loss (q : QueryStrategy n m) (h : n ≤ N) (μ : ℝ) (P : Measure ℝ)
    [IsProbabilityMeasure P] : (q.reportPrefix N).loss μ P = q.loss μ P := by
  let e := Fin.castLEEmb h
  rw [loss_input,loss_input]
  have he (z : q.seed.space × (Fin N → ℝ)) :
    (q.reportPrefix N).output z = q.output (z.1,fun i => z.2 (e i)) := by
    change clipLocation (q.decode (z.1,(q.policy.reportPrefix N).record z)) =
      clipLocation (q.decode (z.1,q.policy.record (z.1,fun i => z.2 (e i))))
    rw [q.policy.reportPrefix_record h z.1 z.2]
  change (∫ z : q.seed.space × (Fin N → ℝ), ((q.reportPrefix N).output z-μ)^2
    ∂q.seed.law.prod (copies P N)) = ∫ z, (q.output z-μ)^2 ∂q.seed.law.prod (copies P n)
  simp_rw [he]
  exact (preserved_integral ((MeasurePreserving.id q.seed.law).prod (sublist_law P e))
    ((q.output_meas.sub_const μ).pow_const 2)).symm

theorem reportPrefix_risk (q : QueryStrategy n m) (h : n ≤ N) (ε : ℝ) :
    (q.reportPrefix N).risk ε = q.risk ε := by
  unfold risk
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨μ,hμ,P,hP,rfl⟩
    let _ := hP.1
    exact ⟨μ,hμ,P,hP,q.reportPrefix_loss h μ P⟩
  · rintro ⟨μ,hμ,P,hP,rfl⟩
    let _ := hP.1
    exact ⟨μ,hμ,P,hP,(q.reportPrefix_loss h μ P).symm⟩

end QueryStrategy
end
end V8.RealModel

