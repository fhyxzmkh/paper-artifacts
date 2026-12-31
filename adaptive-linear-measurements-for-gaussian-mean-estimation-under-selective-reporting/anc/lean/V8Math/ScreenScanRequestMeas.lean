import V8Math.ScreenScanRequest

open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace V8.RealModel
noncomputable section
namespace ScanRequest

variable {L A S X : Type} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace X]

theorem labelled_meas (q : ScanRequest L A S) (future : List L)
    (hNeeds : ∀ i, Measurable (q.needs i)) (hSkip : ∀ i, Measurable (q.skip i))
    (hRead : ∀ i, Measurable (fun p : S × A => q.read i p.1 p.2))
    {s : X → S} (hs : Measurable s) {a : X → L → A} (ha : ∀ i, Measurable (fun x => a x i)) :
    Measurable (fun x => q.labelled (a x) future (s x)) := by
  induction future generalizing s with
  | nil => exact hs
  | cons i future ih =>
    have hn : MeasurableSet {x : X | q.needs i (s x) = true} :=
      measurableSet_eq_fun ((hNeeds i).comp hs) measurable_const
    have hr := (hRead i).comp (hs.prodMk (ha i))
    have hStep : Measurable (fun x : X => if q.needs i (s x) then
        q.read i (s x) (a x i) else q.skip i (s x)) :=
      Measurable.ite hn hr ((hSkip i).comp hs)
    exact ih hStep

theorem sequential_meas (q : ScanRequest L A S) (future : List L)
    (hNeeds : ∀ i, Measurable (q.needs i)) (hSkip : ∀ i, Measurable (q.skip i))
    (hRead : ∀ i, Measurable (fun p : S × A => q.read i p.1 p.2))
    {n : ℕ} {s : X → S} (hs : Measurable s)
    {a : X → Fin n → A} (ha : Measurable a) :
    Measurable (fun x => q.sequential future (s x) (a x)) := by
  induction future generalizing n s with
  | nil => exact hs
  | cons i future ih =>
    have hn : MeasurableSet {x : X | q.needs i (s x) = true} :=
      measurableSet_eq_fun ((hNeeds i).comp hs) measurable_const
    have hsk := ih ((hSkip i).comp hs) ha
    cases n with
    | zero => exact Measurable.ite hn hs hsk
    | succ n =>
      have hTail : Measurable (fun x : X => fun j : Fin n => a x j.succ) :=
        Measurable.of_eval fun j => (measurable_pi_apply j.succ).comp ha
      have hNext := (hRead i).comp (hs.prodMk ((measurable_pi_apply (0 : Fin (n+1))).comp ha))
      exact Measurable.ite hn (ih hNext hTail) hsk

theorem labelled_sequential_simulation {n : ℕ} (q : ScanRequest (Fin n) A S)
    (future : List (Fin n)) (hf : future.Nodup) (s : S) (P : Measure A) [IsProbabilityMeasure P]
    (hNeeds : ∀ i, Measurable (q.needs i)) (hSkip : ∀ i, Measurable (q.skip i))
    (hRead : ∀ i, Measurable (fun p : S × A => q.read i p.1 p.2)) :
    (Measure.pi (fun _ : Fin n => P)).map (fun a => q.labelled a future s) =
      (Measure.pi (fun _ : Fin n => P)).map (q.sequential future s) :=
  q.labelled_eq_sequential_law future hf s P
    (q.labelled_meas future hNeeds hSkip hRead measurable_const (fun i => measurable_pi_apply i))
    (q.sequential_meas future hNeeds hSkip hRead measurable_const measurable_id)

end ScanRequest
end
end V8.RealModel