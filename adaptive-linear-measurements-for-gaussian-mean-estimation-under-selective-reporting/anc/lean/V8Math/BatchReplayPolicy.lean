import V8Math.BatchReplay
import V8Math.BatchMinimax

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 280000

namespace V8.RealModel
noncomputable section
namespace BatchReplay

/-- Position of an accepted local query within the physical answer record. -/
def batchSlot {m c : ℕ} (used : ℕ) (hfit : used+c ≤ m) (i : Fin c) : Fin m :=
  ⟨used+i.val,(Nat.add_lt_add_left i.isLt used).trans_le hfit⟩

theorem localSlot_batchSlot {m c : ℕ} (used : ℕ) (hfit : used+c ≤ m) (i : Fin c) :
    localSlot used (batchSlot used hfit i) = Fin.castLE (by omega) i := by
  apply Fin.ext
  change used+i.val-used = i.val
  omega

namespace Program

variable {I S A : Type} [MeasurableSpace S] [MeasurableSpace A] {m : ℕ}
variable (p : Program I S A m)

def linearPolicy (r : ℕ) : LinearPolicy I m S where
  rows := fun z => (p.replay r z).rows
  measurable := measurable_fst.comp (measurable_snd.comp (p.replay_meas r))
  prior := by
    intro s y z i h
    rcases p.replay_matches_or_retains s r i h with he|hh
    · exact congrArg (fun u : State I A m => u.rows i) he
    · exact hh.2.2

def calendar (r : ℕ) : BatchCalendar (p.linearPolicy r) r where
  count := fun j z => (p.replay (min j r) z).used
  meas := fun _ => measurable_fst.comp (p.replay_meas _)
  start := by intro z; simp [replay]
  bounded := fun j z => p.replay_bounded (min j r) z
  grows := fun j z => p.replay_monotone z (min_le_min_right r (Nat.le_succ j))
  before := by
    intro j s y z h
    have hcurr := p.replay_congr s (min j r) h
    have hnext : p.replay (min (j+1) r) (s,z) = p.replay (min (j+1) r) (s,y) := by
      by_cases hj : j < r
      · rw [min_eq_left hj.le] at hcurr h
        rw [min_eq_left (Nat.succ_le_of_lt hj),replay,replay,hcurr]
        exact p.advance_congr j s (p.replay j (s,y)) h
      · rw [min_eq_right ((not_lt.mp hj).trans (Nat.le_succ j))]
        simpa only [min_eq_right (not_lt.mp hj)] using hcurr
    refine ⟨congrArg State.used hnext,?_⟩
    intro i hi
    have hz : i.val < (p.replay (min (j+1) r) (s,z)).used := by rwa [hnext]
    have hzr := p.replay_retains (s,z) (min_le_right (j+1) r) hz
    have hyr := p.replay_retains (s,y) (min_le_right (j+1) r) hi
    exact hzr.trans ((congrArg (fun u : State I A m => u.rows i) hnext).trans hyr.symm)
  done := by
    intro z i hi
    exact p.replay_unused z r i (by simpa only [min_self] using hi)

theorem linearPolicy_rows_in_batch (r j : ℕ) (hj : j < r) (z : S × Answers m) :
    let u := p.replay j z
    let q := p.proposal j z.1 z.2 u
    u.stopped = false → ∀ (hfit : u.used+q.count ≤ m) (i : Fin q.count),
      (p.linearPolicy r).rows z (batchSlot u.used hfit i) =
        q.rows (localSlot u.used (batchSlot u.used hfit i)) := by
  intro u q hopen hfit i
  let k := batchSlot u.used hfit i
  have hn : p.replay (j+1) z =
      (u.used+q.count,appendRows u.used q.count u.rows q.rows,q.metadata,false) :=
    p.advance_accept j z.1 z.2 u hopen hfit
  have hk : k.val < (p.replay (j+1) z).used := by
    rw [hn]
    exact Nat.add_lt_add_left i.isLt u.used
  calc
    _ = (p.replay (j+1) z).rows k := p.replay_retains z (Nat.succ_le_of_lt hj) hk
    _ = _ := by
      rw [hn]
      exact appendRows_inside (show u.used ≤ k.val from Nat.le_add_right _ _)
        (Nat.add_lt_add_left i.isLt u.used)

theorem record_in_batch [Fintype I] (r j : ℕ) (hj : j < r) (w : S × (I → ℝ)) :
    let z := (w.1,(p.linearPolicy r).record w)
    let u := p.replay j z
    let q := p.proposal j z.1 z.2 u
    u.stopped = false → ∀ (hfit : u.used+q.count ≤ m) (i : Fin q.count),
      (p.linearPolicy r).record w (batchSlot u.used hfit i) =
        rowRead (q.rows (localSlot u.used (batchSlot u.used hfit i))) w.2 := by
  intro z u q hopen hfit i
  rw [LinearPolicy.record_eq]
  change rowRead ((p.linearPolicy r).rows z (batchSlot u.used hfit i)) w.2 = _
  rw [p.linearPolicy_rows_in_batch r j hj z hopen hfit i]

theorem replay_subsets
    (h : ∀ j v i k, (p.propose j v).rows i k = 0 ∨ (p.propose j v).rows i k = 1)
    (r : ℕ) (z : S × Answers m) (i : Fin m) (k : I) :
    (p.replay r z).rows i k = 0 ∨ (p.replay r z).rows i k = 1 := by
  induction r with
  | zero => exact Or.inl rfl
  | succ j ih =>
    let u := p.replay j z
    let q := p.proposal j z.1 z.2 u
    change (p.advance j z.1 z.2 u).rows i k = 0 ∨ (p.advance j z.1 z.2 u).rows i k = 1
    by_cases hs : u.stopped = true
    · rw [p.advance_frozen j z.1 z.2 u hs]
      exact ih
    · have hs0 : u.stopped = false := by
        cases hh : u.stopped with
        | false => rfl
        | true => exact False.elim (hs hh)
      by_cases hf : u.used+q.count ≤ m
      · rw [p.advance_accept j z.1 z.2 u hs0 hf]
        change appendRows u.used q.count u.rows q.rows i k = 0 ∨
          appendRows u.used q.count u.rows q.rows i k = 1
        by_cases hi : u.used ≤ i.val ∧ i.val < u.used+q.count
        · simp only [appendRows,ite_eq_left hi]
          exact h j (z.1,u.used,u.metadata,prefixAnswers u.used z.2) (localSlot u.used i) k
        · simpa only [appendRows,ite_eq_right hi] using ih
      · rw [p.advance_reject j z.1 z.2 u hs0 (lt_of_not_ge hf)]
        exact ih

def decode (r : ℕ) (readout : S × ℕ × A × Answers m → ℝ) (z : S × Answers m) : ℝ :=
  let u := p.replay r z
  if u.stopped = true then 0 else readout (z.1,u.used,u.metadata,prefixAnswers u.used z.2)

theorem decode_meas (r : ℕ) {readout : S × ℕ × A × Answers m → ℝ} (h : Measurable readout) :
    Measurable (p.decode r readout) := by
  have hu : Measurable (fun z => (p.replay r z).used) :=
    measurable_fst.comp (p.replay_meas r)
  have ha : Measurable (fun z => (p.replay r z).metadata) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (p.replay_meas r)))
  have hs : Measurable (fun z => (p.replay r z).stopped) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (p.replay_meas r)))
  have hp : Measurable (fun z => prefixAnswers (p.replay r z).used z.2) :=
    (prefixAnswers_meas m).comp (hu.prodMk measurable_snd)
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const
    (h.comp (measurable_fst.prodMk (hu.prodMk (ha.prodMk hp))))

variable {N : ℕ} {seed : QuerySeed}

def toStrategy (q : Program (Fin N) seed.space A m) (r : ℕ)
    {readout : seed.space × ℕ × A × Answers m → ℝ} (h : Measurable readout) :
    QueryStrategy N m where
  seed := seed
  policy := q.linearPolicy r
  decode := q.decode r readout
  meas := q.decode_meas r h

theorem toStrategy_fits (q : Program (Fin N) seed.space A m) (r : ℕ)
    {readout : seed.space × ℕ × A × Answers m → ℝ} (h : Measurable readout) :
    (q.toStrategy r h).Fits r := ⟨q.calendar r⟩

theorem toStrategy_subsets (q : Program (Fin N) seed.space A m) (r : ℕ)
    {readout : seed.space × ℕ × A × Answers m → ℝ} (h : Measurable readout)
    (hrows : ∀ j v i k, (q.propose j v).rows i k = 0 ∨ (q.propose j v).rows i k = 1) :
    (q.toStrategy r h).Subsets :=
  fun z i k => q.replay_subsets hrows r z i k

theorem toStrategy_output_abort (q : Program (Fin N) seed.space A m) (r : ℕ)
    {readout : seed.space × ℕ × A × Answers m → ℝ} (h : Measurable readout)
    (w : seed.space × (Fin N → ℝ))
    (hstop : (q.replay r (w.1,(q.linearPolicy r).record w)).stopped = true) :
    (q.toStrategy r h).output w = 0 := by
  change clipLocation (q.decode r readout (w.1,(q.linearPolicy r).record w)) = 0
  rw [decode,ite_eq_left hstop]
  norm_num [clipLocation]

theorem toStrategy_output_complete (q : Program (Fin N) seed.space A m) (r : ℕ)
    {readout : seed.space × ℕ × A × Answers m → ℝ} (h : Measurable readout)
    (w : seed.space × (Fin N → ℝ)) :
    let z := (w.1,(q.linearPolicy r).record w)
    let u := q.replay r z
    u.stopped = false →
      (q.toStrategy r h).output w =
        clipLocation (readout (w.1,u.used,u.metadata,prefixAnswers u.used z.2)) := by
  intro z u hstop
  change clipLocation (q.decode r readout z) = _
  have hs : (q.replay r z).stopped ≠ true := by
    rw [show (q.replay r z).stopped = false from hstop]
    decide
  rw [decode,ite_eq_right hs]

end Program
end BatchReplay
end
end V8.RealModel
