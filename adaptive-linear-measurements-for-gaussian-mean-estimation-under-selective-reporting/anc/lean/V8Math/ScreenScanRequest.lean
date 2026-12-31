import V8Math.DeferredQuery

open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel
noncomputable section

/-- An observation is requested only when the current state requires it. -/
structure ScanRequest (L A S : Type) where
  needs : L → S → Bool
  skip : L → S → S
  read : L → S → A → S

namespace ScanRequest

variable {L A S : Type}

def labelled (q : ScanRequest L A S) (sample : L → A) (future : List L) (state : S) : S :=
  future.foldl (fun s i => if q.needs i s then q.read i s (sample i) else q.skip i s) state

def sequential (q : ScanRequest L A S) :
    {n : ℕ} → List L → S → (Fin n → A) → S
  | _, [], s, _ => s
  | n, i::xs, s, x =>
    if q.needs i s then
      match n with
      | 0 => s
      | _+1 => sequential q xs (q.read i s (x 0)) (fun j => x j.succ)
    else sequential q xs (q.skip i s) x

private theorem remaining_addresses {n : ℕ} {e : Fin (n+1) → L} (i : L) (xs : List L)
    (h : ∀ j ∈ i::xs, ∃ a, e a = j) (hi : i ∉ xs) {a : Fin (n+1)} (ha : e a = i) :
    ∀ j ∈ xs, ∃ b : Fin n, e (a.succAbove b) = j := by
  intro j hj
  obtain ⟨b,hb⟩ := h j (List.mem_cons_of_mem _ hj)
  have hn : b ≠ a := by
    rintro rfl
    exact hi ((hb.symm.trans ha) ▸ hj)
  obtain ⟨b',rfl⟩ := Fin.exists_succAbove_eq hn
  exact ⟨b',hb⟩

def requestPlan (q : ScanRequest L A S) :
    {n : ℕ} → (future : List L) → (e : Fin n → L) → future.Nodup →
      (∀ i ∈ future, ∃ j, e j = i) → S → DeferredQuery A S n
  | _, [], _, _, _, s => .done s
  | n, i::xs, e, hND, hAvail, s =>
    if q.needs i s then
      match n, e, hAvail with
      | 0, _, h => Fin.elim0 ((h i (List.mem_cons_self ..)).choose)
      | _+1, e, h =>
        let a := (h i (List.mem_cons_self ..)).choose
        let ha : e a = i := (h i (List.mem_cons_self ..)).choose_spec
        .request a fun v => requestPlan q xs (e ∘ a.succAbove) (List.nodup_cons.mp hND).2
          (remaining_addresses i xs h (List.nodup_cons.mp hND).1 ha) (q.read i s v)
    else requestPlan q xs e (List.nodup_cons.mp hND).2
      (fun j hj => hAvail j (List.mem_cons_of_mem _ hj)) (q.skip i s)

theorem requestPlan_evaluate (q : ScanRequest L A S) {n : ℕ} (future : List L)
    (e : Fin n → L) (hND : future.Nodup) (hAvail : ∀ i ∈ future, ∃ j, e j=i)
    (s : S) (a : L → A) :
    (q.requestPlan future e hND hAvail s).evaluate (a ∘ e) = q.labelled a future s := by
  induction future generalizing n s with
  | nil => rfl
  | cons i xs ih =>
    cases n with
    | zero => exact Fin.elim0 ((hAvail i (List.mem_cons_self ..)).choose)
    | succ n =>
      by_cases h : q.needs i s = true
      · rw [requestPlan,ite_eq_left h]
        let j := (hAvail i (List.mem_cons_self ..)).choose
        have hj : e j = i := (hAvail i (List.mem_cons_self ..)).choose_spec
        simp only [DeferredQuery.evaluate,labelled,List.foldl_cons,h,ite_true]
        change (q.requestPlan xs (e ∘ j.succAbove) _ _ (q.read i s (a (e j)))).evaluate
          (a ∘ (e ∘ j.succAbove)) = _
        rw [hj,ih]
        rfl
      · rw [requestPlan,ite_eq_right h,ih]
        simp [labelled,h]

theorem requestPlan_packed (q : ScanRequest L A S) {n : ℕ} (future : List L)
    (e : Fin n → L) (hND : future.Nodup) (hAvail : ∀ i ∈ future, ∃ j, e j=i)
    (s : S) (a : Fin n → A) :
    (q.requestPlan future e hND hAvail s).packed a = q.sequential (n:=n) future s a := by
  induction future generalizing n s with
  | nil => rfl
  | cons i xs ih =>
    cases n with
    | zero => exact Fin.elim0 ((hAvail i (List.mem_cons_self ..)).choose)
    | succ n =>
      by_cases h : q.needs i s = true
      · rw [requestPlan,ite_eq_left h,sequential,ite_eq_left h]
        simp only [DeferredQuery.packed,Fin.succAbove_zero]
        apply ih
      · rw [requestPlan,ite_eq_right h,sequential,ite_eq_right h,ih]

theorem labelled_eq_sequential_law {n : ℕ} [MeasurableSpace A] [MeasurableSpace S]
    (q : ScanRequest (Fin n) A S) (future : List (Fin n)) (hf : future.Nodup) (s : S)
    (P : Measure A) [IsProbabilityMeasure P]
    (h₁ : Measurable (fun a => q.labelled a future s))
    (h₂ : Measurable (q.sequential (n:=n) future s)) :
    (Measure.pi (fun _ : Fin n => P)).map (fun a => q.labelled a future s) =
      (Measure.pi (fun _ : Fin n => P)).map (q.sequential (n:=n) future s) := by
  let d := q.requestPlan future id hf (fun i _ => ⟨i,rfl⟩) s
  have he : d.evaluate = fun a => q.labelled a future s := by
    funext a
    exact q.requestPlan_evaluate future id hf (fun i _ => ⟨i,rfl⟩) s a
  have hp : d.packed = q.sequential (n:=n) future s := by
    funext a
    exact q.requestPlan_packed future id hf (fun i _ => ⟨i,rfl⟩) s a
  rw [← he,← hp]
  exact DeferredQuery.evaluate_law P d (he.symm ▸ h₁) (hp.symm ▸ h₂)

end ScanRequest
end
end V8.RealModel