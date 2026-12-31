import V8Math.ScreenScanRequestMeas

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace V8.RealModel
noncomputable section
namespace ScanRequest

variable {X Y L S A : Type}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace A]

structure MeasurableFamily (q : X → ScanRequest L A S) : Prop where
  needs : ∀ i, Measurable (fun p : X × S => (q p.1).needs i p.2)
  skip : ∀ i, Measurable (fun p : X × S => (q p.1).skip i p.2)
  read : ∀ i, Measurable (fun p : X × S × A => (q p.1).read i p.2.1 p.2.2)

theorem MeasurableFamily.labelled {q : X → ScanRequest L A S} (hq : MeasurableFamily q)
    (future : List L) {x : Y → X} (hx : Measurable x) {s : Y → S} (hs : Measurable s)
    {a : Y → L → A} (ha : ∀ i, Measurable (fun y => a y i)) :
    Measurable (fun y => (q (x y)).labelled (a y) future (s y)) := by
  induction future generalizing s with
  | nil => exact hs
  | cons i rest ih =>
    have hn := measurableSet_eq_fun ((hq.needs i).comp (hx.prodMk hs)) (measurable_const (a:=true))
    have hStep : Measurable (fun y => if (q (x y)).needs i (s y) then
        (q (x y)).read i (s y) (a y i) else (q (x y)).skip i (s y)) :=
      Measurable.ite hn ((hq.read i).comp (hx.prodMk (hs.prodMk (ha i))))
        ((hq.skip i).comp (hx.prodMk hs))
    exact ih hStep

theorem MeasurableFamily.sequential {q : X → ScanRequest L A S} (hq : MeasurableFamily q)
    (future : List L) {x : Y → X} (hx : Measurable x) {s : Y → S} (hs : Measurable s)
    {n : ℕ} {a : Y → Fin n → A} (ha : Measurable a) :
    Measurable (fun y => (q (x y)).sequential future (s y) (a y)) := by
  induction future generalizing n s with
  | nil => exact hs
  | cons i rest ih =>
    have hn := measurableSet_eq_fun ((hq.needs i).comp (hx.prodMk hs)) (measurable_const (a:=true))
    have hsk := ih ((hq.skip i).comp (hx.prodMk hs)) ha
    cases n with
    | zero => exact Measurable.ite hn hs hsk
    | succ n =>
      have hTail : Measurable (fun y : Y => fun j : Fin n => a y j.succ) :=
        Measurable.of_eval fun j => (measurable_pi_apply j.succ).comp ha
      have hNext := (hq.read i).comp (hx.prodMk (hs.prodMk ((measurable_pi_apply (0 : Fin (n+1))).comp ha)))
      exact Measurable.ite hn (ih hNext hTail) hsk

theorem map_uncurry_congr {Z : Type} [MeasurableSpace Z] (P : Measure X) (Q : Measure Y) [SFinite Q]
    {f g : X × Y → Z} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, Q.map (fun y => f (x,y)) = Q.map (fun y => g (x,y))) :
    (P.prod Q).map (fun z => (z.1,f z)) = (P.prod Q).map (fun z => (z.1,g z)) := by
  have mF := measurable_fst.prodMk hf
  have mG := measurable_fst.prodMk hg
  ext s hs
  rw [Measure.map_apply mF hs,Measure.map_apply mG hs,Measure.prod_apply (mF hs),Measure.prod_apply (mG hs)]
  apply lintegral_congr
  intro x
  have hS : MeasurableSet ((fun z : Z => (x,z)) ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
  have hf' : Measurable (fun y : Y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  have hg' : Measurable (fun y : Y => g (x,y)) := hg.comp (measurable_const.prodMk measurable_id)
  have he := congrArg (fun μ : Measure Z => μ ((fun z : Z => (x,z)) ⁻¹' s)) (h x)
  rw [Measure.map_apply hf' hS,Measure.map_apply hg' hS] at he
  exact he

theorem MeasurableFamily.joint_simulation {n : ℕ} {q : X → ScanRequest (Fin n) A S}
    (hq : MeasurableFamily q) (P : Measure X) (Q : Measure A) [IsProbabilityMeasure Q]
    (future : List (Fin n)) (hf : future.Nodup) (s : S) :
    let R := Measure.pi (fun _ : Fin n => Q)
    (P.prod R).map (fun z : X × (Fin n → A) => (z.1,(q z.1).labelled z.2 future s)) =
      (P.prod R).map (fun z : X × (Fin n → A) => (z.1,(q z.1).sequential future s z.2)) := by
  let R := Measure.pi (fun _ : Fin n => Q)
  have mL : Measurable (fun z : X × (Fin n → A) => (q z.1).labelled z.2 future s) :=
    hq.labelled future measurable_fst measurable_const (fun i => (measurable_pi_apply i).comp measurable_snd)
  have mS : Measurable (fun z : X × (Fin n → A) => (q z.1).sequential future s z.2) :=
    hq.sequential future measurable_fst measurable_const measurable_snd
  apply map_uncurry_congr P R mL mS
  intro x
  exact (q x).labelled_eq_sequential_law future hf s Q
    (mL.comp (measurable_const.prodMk measurable_id))
    (mS.comp (measurable_const.prodMk measurable_id))

end ScanRequest
end
end V8.RealModel