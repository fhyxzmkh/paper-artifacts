import V8Math.OrderSample

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace V8.RealModel
noncomputable section

/-- A request chooses an unused coordinate before seeing its value. Each successor
has that coordinate removed from its remaining input. -/
inductive DeferredQuery (A B : Type) : ℕ → Type
  | done {n : ℕ} (result : B) : DeferredQuery A B n
  | request {n : ℕ} (i : Fin (n+1)) (next : A → DeferredQuery A B n) :
      DeferredQuery A B (n+1)

namespace DeferredQuery

variable {A B : Type}

def evaluate : {n : ℕ} → DeferredQuery A B n → (Fin n → A) → B
  | _, .done r, _ => r
  | _, .request i next, x => evaluate (next (x i)) (fun j => x (i.succAbove j))

def packed : {n : ℕ} → DeferredQuery A B n → (Fin n → A) → B
  | _, .done r, _ => r
  | _, .request _ next, x => packed (next (x 0)) (fun j => x ((0 : Fin _).succAbove j))

theorem evaluate_split [MeasurableSpace A] {n : ℕ} (i : Fin (n+1))
    (next : A → DeferredQuery A B n) (u : A × (Fin n → A)) :
    (DeferredQuery.request i next).evaluate
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) i).symm u) =
      (next u.1).evaluate u.2 := by
  change (next (Fin.insertNth (α:=fun _ => A) i u.1 u.2 i)).evaluate (fun j => Fin.insertNth (α:=fun _ => A) i u.1 u.2 (i.succAbove j)) = _
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem packed_split [MeasurableSpace A] {n : ℕ} (i : Fin (n+1))
    (next : A → DeferredQuery A B n) (u : A × (Fin n → A)) :
    (DeferredQuery.request i next).packed
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0).symm u) =
      (next u.1).packed u.2 := by
  change (next (Fin.insertNth (α:=fun _ => A) (0 : Fin (n+1)) u.1 u.2 0)).packed (fun j => Fin.insertNth (α:=fun _ => A) (0 : Fin (n+1)) u.1 u.2 ((0 : Fin (n+1)).succAbove j)) = _
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem evaluate_law [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) [IsProbabilityMeasure P] {n : ℕ}
    (q : DeferredQuery A B n) (me : Measurable q.evaluate) (mp : Measurable q.packed) :
    (Measure.pi (fun _ : Fin n => P)).map q.evaluate =
      (Measure.pi (fun _ : Fin n => P)).map q.packed := by
  induction q with
  | done result => rfl
  | @request n i next ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) i
    let p := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0
    let sample := Measure.pi (fun _ : Fin n => P)
    have hE : MeasurePreserving e.symm (P.prod sample) (Measure.pi (fun _ : Fin (n+1) => P)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) i).symm
    have hP : MeasurePreserving p.symm (P.prod sample) (Measure.pi (fun _ : Fin (n+1) => P)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) 0).symm
    have hEm (a : A) : Measurable (next a).evaluate := by
      have h := (me.comp e.symm.measurable).comp ((measurable_const (a:=a)).prodMk (measurable_id (α:=Fin n → A)))
      simpa only [Function.comp_def,e,evaluate_split,id_eq] using h
    have hPm (a : A) : Measurable (next a).packed := by
      have h := (mp.comp p.symm.measurable).comp ((measurable_const (a:=a)).prodMk (measurable_id (α:=Fin n → A)))
      simpa only [Function.comp_def,p,packed_split,id_eq] using h
    apply Measure.ext
    intro T hT
    rw [Measure.map_apply me hT,Measure.map_apply mp hT]
    have hI : (Measure.pi (fun _ : Fin (n+1) => P))
        ((DeferredQuery.request i next).evaluate ⁻¹' T) =
      (P.prod sample) (e.symm ⁻¹' ((DeferredQuery.request i next).evaluate ⁻¹' T)) := by
      rw [← Measure.map_apply e.symm.measurable (me hT),hE.map_eq]
    have hJ : (Measure.pi (fun _ : Fin (n+1) => P))
        ((DeferredQuery.request i next).packed ⁻¹' T) =
      (P.prod sample) (p.symm ⁻¹' ((DeferredQuery.request i next).packed ⁻¹' T)) := by
      rw [← Measure.map_apply p.symm.measurable (mp hT),hP.map_eq]
    rw [hI,hJ,Measure.prod_apply (e.symm.measurable (me hT)),Measure.prod_apply (p.symm.measurable (mp hT))]
    apply lintegral_congr
    intro a
    change sample ((fun u => (DeferredQuery.request i next).evaluate (e.symm (a,u))) ⁻¹' T) =
      sample ((fun u => (DeferredQuery.request i next).packed (p.symm (a,u))) ⁻¹' T)
    simp only [e,p,evaluate_split,packed_split]
    rw [← Measure.map_apply (hEm a) hT,← Measure.map_apply (hPm a) hT]
    exact congrArg (fun μ => μ T) (ih a (hEm a) (hPm a))

end DeferredQuery
end
end V8.RealModel