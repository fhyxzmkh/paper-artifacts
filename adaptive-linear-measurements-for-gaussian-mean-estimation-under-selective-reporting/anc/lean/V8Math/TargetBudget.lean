import V8Math.IndividualBatch

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace V8.RealModel
noncomputable section

open Classical in
/-- The least feasible natural budget, with infinity for an empty feasible set. -/
def leastBudget (feasible : ℕ → Prop) : WithTop ℕ :=
  if h : ∃ m, feasible m then (Nat.find h : WithTop ℕ) else ⊤

theorem leastBudget_le_iff {feasible : ℕ → Prop} {M : ℕ} :
    leastBudget feasible ≤ (M : WithTop ℕ) ↔ ∃ m ≤ M, feasible m := by
  classical
  by_cases h : ∃ m, feasible m
  · rw [leastBudget,dite_eq_left h]
    norm_cast
    constructor
    · exact fun hM => ⟨Nat.find h,hM,Nat.find_spec h⟩
    · rintro ⟨m,hm,hp⟩
      exact (Nat.find_min' h hp).trans hm
  · rw [leastBudget,dite_eq_right h]
    constructor
    · intro hM
      simp at hM
    · rintro ⟨m,_,hp⟩
      exact (h ⟨m,hp⟩).elim

theorem leastBudget_eq_top {feasible : ℕ → Prop} :
    leastBudget feasible = ⊤ ↔ ¬∃ m, feasible m := by
  classical
  by_cases h : ∃ m, feasible m <;> simp [leastBudget,h]

theorem leastBudget_spec {feasible : ℕ → Prop} {m : ℕ}
    (hm : leastBudget feasible = (m : WithTop ℕ)) : feasible m := by
  classical
  by_cases h : ∃ m, feasible m
  · have he : Nat.find h = m := by simpa [leastBudget,h] using hm
    exact he ▸ Nat.find_spec h
  · simp [leastBudget,h] at hm

def targetReportBudget (ε δ : ℝ) : WithTop ℕ :=
  leastBudget (fun N => individualMinimax N ε ≤ δ^2)

def targetQueryBudget (N r : ℕ) (ε δ : ℝ) : WithTop ℕ :=
  leastBudget (fun m => m ≤ N ∧ batchMinimax N m r ε ≤ δ^2)

theorem targetQueryBudget_eq_top {N r : ℕ} {ε δ : ℝ} :
    targetQueryBudget N r ε δ = ⊤ ↔ ∀ m ≤ N, δ^2 < batchMinimax N m r ε := by
  rw [targetQueryBudget,leastBudget_eq_top]
  push Not
  rfl

theorem targetQueryBudget_spec {N r m : ℕ} {ε δ : ℝ}
    (hm : targetQueryBudget N r ε δ = (m : WithTop ℕ)) :
    m ≤ N ∧ batchMinimax N m r ε ≤ δ^2 :=
  leastBudget_spec hm

theorem targetReportBudget_le_of_query {N r m : ℕ} {ε δ : ℝ}
    (hm : targetQueryBudget N r ε δ ≤ (m : WithTop ℕ)) :
    targetReportBudget ε δ ≤ (N : WithTop ℕ) := by
  obtain ⟨l,_,_,hl⟩ := leastBudget_le_iff.mp hm
  exact leastBudget_le_iff.mpr ⟨N,le_rfl,(individual_le_batch N l r ε).trans hl⟩

namespace BatchCalendar
variable {I S : Type} [Fintype I] [MeasurableSpace S]
variable {m r s : ℕ} {p : LinearPolicy I m S}

/-- An existing calendar remains valid with more available batches. -/
def extend (c : BatchCalendar p r) (hr : r ≤ s) : BatchCalendar p s where
  count := c.count
  meas := c.meas
  start := c.start
  bounded := c.bounded
  grows := c.grows
  before := c.before
  done y i hi := c.done y i ((monotone_nat_of_le_succ (fun j => c.grows j y) hr).trans hi)

end BatchCalendar

theorem batch_all_of_ge (N m r : ℕ) (ε : ℝ) (hr : m ≤ r) :
    batchMinimax N m r ε = adaptiveMinimax N m ε := by
  have h : (fun q : QueryStrategy N m => q.Fits r) = fun _ => True :=
    funext fun q => propext ⟨fun _ => trivial,
      fun _ => ⟨(BatchCalendar.everyRow q.policy).extend hr⟩⟩
  rw [batchMinimax,h]
  rfl

theorem targetQueryBudget_batch_sat {N r : ℕ} (hNr : N ≤ r) (ε δ : ℝ) :
    targetQueryBudget N r ε δ = targetQueryBudget N N ε δ := by
  unfold targetQueryBudget
  congr 1
  funext m
  apply propext
  constructor <;> rintro ⟨hm,hb⟩
  · rw [batch_all_of_ge N m r ε (hm.trans hNr)] at hb
    rw [batch_all_of_ge N m N ε hm]
    exact ⟨hm,hb⟩
  · rw [batch_all_of_ge N m N ε hm] at hb
    rw [batch_all_of_ge N m r ε (hm.trans hNr)]
    exact ⟨hm,hb⟩

end
end V8.RealModel

