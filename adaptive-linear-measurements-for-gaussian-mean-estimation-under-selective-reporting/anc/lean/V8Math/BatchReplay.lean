import V8Math.LinearPolicy

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace BatchReplay

abbrev Answers (m : ℕ) := Fin m → ℝ
abbrev Rows (I : Type) (m : ℕ) := Fin m → I → ℝ

/-- A proposal gives the exact number of rows in the next batch, in local slot order. -/
abbrev Proposal (I A : Type) (m : ℕ) := ℕ × Rows I m × A

abbrev Proposal.count {I A : Type} {m : ℕ} (p : Proposal I A m) := p.1
abbrev Proposal.rows {I A : Type} {m : ℕ} (p : Proposal I A m) := p.2.1
abbrev Proposal.metadata {I A : Type} {m : ℕ} (p : Proposal I A m) := p.2.2

abbrev State (I A : Type) (m : ℕ) := ℕ × Rows I m × A × Bool

abbrev State.used {I A : Type} {m : ℕ} (u : State I A m) := u.1
abbrev State.rows {I A : Type} {m : ℕ} (u : State I A m) := u.2.1
abbrev State.metadata {I A : Type} {m : ℕ} (u : State I A m) := u.2.2.1
abbrev State.stopped {I A : Type} {m : ℕ} (u : State I A m) := u.2.2.2

/-- The plan receives the seed, prefix length, metadata, and prefix-masked answers. -/
structure Program (I S A : Type) (m : ℕ) [MeasurableSpace S] [MeasurableSpace A] where
  initial : S → A
  initial_meas : Measurable initial
  propose : ℕ → S × ℕ × A × Answers m → Proposal I A m
  propose_meas : ∀ j, Measurable (propose j)

variable {I S A : Type} [MeasurableSpace S] [MeasurableSpace A] {m : ℕ}

def prefixAnswers (used : ℕ) (y : Answers m) (i : Fin m) : ℝ :=
  if i.val < used then y i else 0

theorem prefixAnswers_meas (m : ℕ) :
    Measurable (fun u : ℕ × Answers m => prefixAnswers u.1 u.2) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd) measurable_const

theorem prefixAnswers_congr {used : ℕ} {y z : Answers m}
    (h : ∀ i : Fin m, i.val < used → z i = y i) :
    prefixAnswers used z = prefixAnswers used y := by
  funext i
  by_cases hi : i.val < used
  · simp only [prefixAnswers,ite_eq_left hi,h i hi]
  · simp only [prefixAnswers,ite_eq_right hi]

def localSlot (used : ℕ) (i : Fin m) : Fin m :=
  ⟨i.val-used,(Nat.sub_le _ _).trans_lt i.isLt⟩

def appendRows (used q : ℕ) (old new : Rows I m) (i : Fin m) : I → ℝ :=
  if used ≤ i.val ∧ i.val < used+q then new (localSlot used i) else old i

theorem appendRows_meas (I : Type) (m : ℕ) :
    Measurable (fun u : (ℕ × ℕ) × (Rows I m × Rows I m) =>
      appendRows u.1.1 u.1.2 u.2.1 u.2.2) := by
  apply measurable_from_prod_countable_right
  intro t
  apply Measurable.of_eval
  intro i
  by_cases hi : t.1 ≤ i.val ∧ i.val < t.1+t.2
  · simpa only [appendRows,ite_eq_left hi,Function.comp_def] using (measurable_pi_apply (localSlot t.1 i)).comp
      (measurable_snd : Measurable (fun u : Rows I m × Rows I m => u.2))
  · simpa only [appendRows,ite_eq_right hi,Function.comp_def] using (measurable_pi_apply i).comp
      (measurable_fst : Measurable (fun u : Rows I m × Rows I m => u.1))

theorem appendRows_before {used q : ℕ} {old new : Rows I m} {i : Fin m}
    (hi : i.val < used) : appendRows used q old new i = old i :=
  ite_eq_right (fun h => hi.not_ge h.1)

theorem appendRows_after {used q : ℕ} {old new : Rows I m} {i : Fin m}
    (hi : used+q ≤ i.val) : appendRows used q old new i = old i :=
  ite_eq_right (fun h => h.2.not_ge hi)

theorem appendRows_inside {used q : ℕ} {old new : Rows I m} {i : Fin m}
    (hi : used ≤ i.val) (hj : i.val < used+q) :
    appendRows used q old new i = new (localSlot used i) :=
  ite_eq_left ⟨hi,hj⟩

namespace Program

variable (p : Program I S A m)

def proposal (j : ℕ) (s : S) (y : Answers m) (u : State I A m) : Proposal I A m :=
  p.propose j (s,u.used,u.metadata,prefixAnswers u.used y)

theorem proposal_meas (j : ℕ) :
    Measurable (fun v : (S × Answers m) × State I A m => p.proposal j v.1.1 v.1.2 v.2) := by
  have hm : Measurable (fun v : (S × Answers m) × State I A m => v.2.used) :=
    measurable_fst.comp measurable_snd
  have ha : Measurable (fun v : (S × Answers m) × State I A m => v.2.metadata) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hp : Measurable (fun v : (S × Answers m) × State I A m =>
      prefixAnswers v.2.used v.1.2) :=
    (prefixAnswers_meas m).comp (hm.prodMk (measurable_snd.comp measurable_fst))
  exact (p.propose_meas j).comp ((measurable_fst.comp measurable_fst).prodMk
    (hm.prodMk (ha.prodMk hp)))

/-- A rejected proposal makes no query and leaves the accepted prefix untouched. -/
def advance (j : ℕ) (s : S) (y : Answers m) (u : State I A m) : State I A m :=
  if u.stopped = true then u else
    let q := p.proposal j s y u
    if u.used+q.count ≤ m then
      (u.used+q.count,appendRows u.used q.count u.rows q.rows,q.metadata,false)
    else (u.used,u.rows,u.metadata,true)

theorem advance_meas (j : ℕ) :
    Measurable (fun v : (S × Answers m) × State I A m => p.advance j v.1.1 v.1.2 v.2) := by
  let q := fun v : (S × Answers m) × State I A m => p.proposal j v.1.1 v.1.2 v.2
  have hq : Measurable q := p.proposal_meas j
  have hu : Measurable (fun v : (S × Answers m) × State I A m => v.2.used) :=
    measurable_fst.comp measurable_snd
  have hr : Measurable (fun v : (S × Answers m) × State I A m => v.2.rows) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have ha : Measurable (fun v : (S × Answers m) × State I A m => v.2.metadata) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hs : Measurable (fun v : (S × Answers m) × State I A m => v.2.stopped) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hqc : Measurable (fun v => (q v).count) := measurable_fst.comp hq
  have hqr : Measurable (fun v => (q v).rows) := measurable_fst.comp (measurable_snd.comp hq)
  have hqa : Measurable (fun v => (q v).metadata) := measurable_snd.comp (measurable_snd.comp hq)
  have happ : Measurable (fun v : (S × Answers m) × State I A m =>
      appendRows v.2.used (q v).count v.2.rows (q v).rows) :=
    (appendRows_meas I m).comp ((hu.prodMk hqc).prodMk (hr.prodMk hqr))
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_snd
    (Measurable.ite (measurableSet_le (hu.add hqc) measurable_const)
      ((hu.add hqc).prodMk (happ.prodMk (hqa.prodMk measurable_const)))
      (hu.prodMk (hr.prodMk (ha.prodMk measurable_const))))

theorem advance_frozen (j : ℕ) (s : S) (y : Answers m) (u : State I A m)
    (h : u.stopped = true) : p.advance j s y u = u :=
  ite_eq_left h

theorem advance_accept (j : ℕ) (s : S) (y : Answers m) (u : State I A m)
    (hopen : u.stopped = false) (hfit : u.used+(p.proposal j s y u).count ≤ m) :
    p.advance j s y u = (u.used+(p.proposal j s y u).count,
      appendRows u.used (p.proposal j s y u).count u.rows (p.proposal j s y u).rows,
      (p.proposal j s y u).metadata,false) := by
  simp [advance,hopen,hfit]

theorem advance_reject (j : ℕ) (s : S) (y : Answers m) (u : State I A m)
    (hopen : u.stopped = false) (hfit : m < u.used+(p.proposal j s y u).count) :
    p.advance j s y u = (u.used,u.rows,u.metadata,true) := by
  simp [advance,hopen,hfit.not_ge]

theorem advance_congr (j : ℕ) (s : S) (u : State I A m) {y z : Answers m}
    (h : ∀ i : Fin m, i.val < u.used → z i = y i) :
    p.advance j s z u = p.advance j s y u := by
  have hq : p.proposal j s z u = p.proposal j s y u := by
    rw [proposal,proposal,prefixAnswers_congr h]
  simp only [advance,hq]

theorem advance_bounded (j : ℕ) (s : S) (y : Answers m) (u : State I A m)
    (h : u.used ≤ m) : (p.advance j s y u).used ≤ m := by
  by_cases hs : u.stopped = true
  · simpa only [advance,ite_eq_left hs] using h
  · by_cases hb : u.used+(p.proposal j s y u).count ≤ m
    · simpa only [advance,ite_eq_right hs,ite_eq_left hb] using hb
    · simpa only [advance,ite_eq_right hs,ite_eq_right hb] using h

theorem advance_grows (j : ℕ) (s : S) (y : Answers m) (u : State I A m) :
    u.used ≤ (p.advance j s y u).used := by
  by_cases hs : u.stopped = true
  · simp only [advance,ite_eq_left hs,le_rfl]
  · by_cases hb : u.used+(p.proposal j s y u).count ≤ m
    · simp only [advance,ite_eq_right hs,ite_eq_left hb]
      exact Nat.le_add_right _ _
    · simp only [advance,ite_eq_right hs,ite_eq_right hb,le_rfl]

theorem advance_retains (j : ℕ) (s : S) (y : Answers m) (u : State I A m) {i : Fin m}
    (hi : i.val < u.used) : (p.advance j s y u).rows i = u.rows i := by
  by_cases hs : u.stopped = true
  · simp only [advance,ite_eq_left hs]
  · by_cases hb : u.used+(p.proposal j s y u).count ≤ m
    · simp only [advance,ite_eq_right hs,ite_eq_left hb]
      exact appendRows_before hi
    · simp only [advance,ite_eq_right hs,ite_eq_right hb]

theorem advance_unused (j : ℕ) (s : S) (y : Answers m) (u : State I A m)
    (hu : ∀ i : Fin m, u.used ≤ i.val → u.rows i = 0) {i : Fin m}
    (hi : (p.advance j s y u).used ≤ i.val) : (p.advance j s y u).rows i = 0 := by
  have hlu := (p.advance_grows j s y u).trans hi
  by_cases hs : u.stopped = true
  · simpa only [advance,ite_eq_left hs] using hu i hlu
  · by_cases hb : u.used+(p.proposal j s y u).count ≤ m
    · have hlast : u.used+(p.proposal j s y u).count ≤ i.val := by
        simpa only [advance,ite_eq_right hs,ite_eq_left hb] using hi
      simp only [advance,ite_eq_right hs,ite_eq_left hb]
      exact (appendRows_after hlast).trans (hu i hlu)
    · simpa only [advance,ite_eq_right hs,ite_eq_right hb] using hu i hlu

def replay : ℕ → S × Answers m → State I A m
  | 0, z => (0,0,p.initial z.1,false)
  | j+1, z => p.advance j z.1 z.2 (replay j z)

theorem replay_meas (j : ℕ) : Measurable (p.replay j) := by
  induction j with
  | zero =>
    exact measurable_const.prodMk (measurable_const.prodMk
      ((p.initial_meas.comp measurable_fst).prodMk measurable_const))
  | succ j ih =>
    exact (p.advance_meas j).comp (measurable_id'.prodMk ih)

theorem replay_bounded (j : ℕ) (z : S × Answers m) : (p.replay j z).used ≤ m := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact p.advance_bounded j z.1 z.2 (p.replay j z) ih

theorem replay_grows (z : S × Answers m) (j : ℕ) :
    (p.replay j z).used ≤ (p.replay (j+1) z).used :=
  p.advance_grows j z.1 z.2 (p.replay j z)

theorem replay_monotone (z : S × Answers m) : Monotone (fun j => (p.replay j z).used) :=
  monotone_nat_of_le_succ (p.replay_grows z)

theorem replay_retains (z : S × Answers m) {j r : ℕ} (hjr : j ≤ r) {i : Fin m}
    (hi : i.val < (p.replay j z).used) :
    (p.replay r z).rows i = (p.replay j z).rows i := by
  induction r,hjr using Nat.le_induction with
  | base => rfl
  | succ r h ih =>
    exact (p.advance_retains r z.1 z.2 (p.replay r z)
      (hi.trans_le (p.replay_monotone z h))).trans ih

theorem replay_unused (z : S × Answers m) (j : ℕ) (i : Fin m)
    (hi : (p.replay j z).used ≤ i.val) : (p.replay j z).rows i = 0 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => exact p.advance_unused j z.1 z.2 (p.replay j z) ih hi

theorem replay_congr (s : S) (j : ℕ) {y z : Answers m}
    (h : ∀ i : Fin m, i.val < (p.replay j (s,y)).used → z i = y i) :
    p.replay j (s,z) = p.replay j (s,y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj := ih (fun i hi => h i (hi.trans_le (p.replay_grows (s,y) j)))
    rw [replay,replay,hj]
    exact p.advance_congr j s (p.replay j (s,y)) (fun i hi => h i
      (hi.trans_le (p.replay_grows (s,y) j)))

theorem replay_matches_or_retains (s : S) (j : ℕ) {y z : Answers m} (i : Fin m)
    (h : ∀ k : Fin m, k < i → y k = z k) :
    p.replay j (s,y) = p.replay j (s,z) ∨
      i.val < (p.replay j (s,y)).used ∧ i.val < (p.replay j (s,z)).used ∧
        (p.replay j (s,y)).rows i = (p.replay j (s,z)).rows i := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    by_cases hi : i.val < (p.replay j (s,y)).used
    · have hz : i.val < (p.replay j (s,z)).used := ih.elim (fun he => by rwa [← he]) (fun he => he.2.1)
      have hr : (p.replay j (s,y)).rows i = (p.replay j (s,z)).rows i :=
        ih.elim (fun he => congrArg (fun u : State I A m => u.rows i) he) (fun he => he.2.2)
      exact Or.inr ⟨hi.trans_le (p.replay_grows (s,y) j),hz.trans_le (p.replay_grows (s,z) j),
        (p.advance_retains j s y (p.replay j (s,y)) hi).trans
          (hr.trans (p.advance_retains j s z (p.replay j (s,z)) hz).symm)⟩
    · have he : p.replay j (s,y) = p.replay j (s,z) :=
        ih.resolve_right (fun hj => hi hj.1)
      apply Or.inl
      rw [replay,replay,← he]
      exact (p.advance_congr j s (p.replay j (s,y)) (fun k hk =>
        (h k (hk.trans_le (not_lt.mp hi))).symm)).symm

theorem replay_frozen (z : S × Answers m) {j r : ℕ} (hjr : j ≤ r)
    (hs : (p.replay j z).stopped = true) : p.replay r z = p.replay j z := by
  induction r,hjr using Nat.le_induction with
  | base => rfl
  | succ r _ ih =>
    rw [replay,ih]
    exact p.advance_frozen r z.1 z.2 (p.replay j z) hs

end Program
end BatchReplay
end
end V8.RealModel
