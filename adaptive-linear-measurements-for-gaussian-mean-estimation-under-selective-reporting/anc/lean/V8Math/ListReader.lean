import V8Math.ReadCache

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- The state may retain the seed, the step counter and the entire past.
    A stopped reader may ignore the remaining values. -/
structure ListReader (I S : Type) [MeasurableSpace I] [MeasurableSpace S] where
  choose : S → I
  step : S × ℝ → S
  mc : Measurable choose
  ms : Measurable step

namespace ListReader
variable {I S : Type} [MeasurableSpace I] [MeasurableSpace S]

def visit (d : ListReader I S) : ℕ → S → (I → ℝ) → S
  | 0, s, _ => s
  | m+1, s, x => visit d m (d.step (s,x (d.choose s))) x

variable [DecidableEq I]

def supply (d : ListReader I S) (p : S × ReadCache I) (z : ℝ) :=
  let i := d.choose p.1
  let v := acceptValue p.2 i z
  (d.step (p.1,v),storeValue p.2 i v)

def replay (d : ListReader I S) : (m : ℕ) → S × ReadCache I → (Fin m → ℝ) → S
  | 0, p, _ => p.1
  | m+1, p, w => replay d m (d.supply p (w 0)) (fun i => w i.succ)

variable [Fintype I] [MeasurableSingletonClass I]

omit [DecidableEq I] in
theorem visit_meas (d : ListReader I S) (m : ℕ) :
    Measurable (Function.uncurry (d.visit m)) := by
  induction m with
  | zero => exact measurable_fst
  | succ m ih =>
    have hv : Measurable (fun p : S × (I → ℝ) => p.2 (d.choose p.1)) :=
      listAt_meas.comp (measurable_snd.prodMk (d.mc.comp measurable_fst))
    exact ih.comp ((d.ms.comp (measurable_fst.prodMk hv)).prodMk measurable_snd)

theorem supply_meas (d : ListReader I S) :
    Measurable (Function.uncurry d.supply) := by
  have hc : Measurable (fun p : (S × ReadCache I) × ℝ => d.choose p.1.1) :=
    d.mc.comp measurable_fst.fst
  have hv : Measurable (fun p : (S × ReadCache I) × ℝ =>
      acceptValue p.1.2 (d.choose p.1.1) p.2) :=
    acceptValue_meas.comp (measurable_fst.snd.prodMk (hc.prodMk measurable_snd))
  exact (d.ms.comp (measurable_fst.fst.prodMk hv)).prodMk
    (storeValue_meas.comp (measurable_fst.snd.prodMk (hc.prodMk hv)))

theorem replay_meas (d : ListReader I S) (m : ℕ) :
    Measurable (Function.uncurry (d.replay m)) := by
  induction m with
  | zero => exact measurable_fst.fst
  | succ m ih =>
    have ht : Measurable (fun w : Fin (m+1) → ℝ => fun i : Fin m => w i.succ) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hv : Measurable (fun p : (S × ReadCache I) × (Fin (m+1) → ℝ) =>
        d.supply p.1 (p.2 0)) :=
      d.supply_meas.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    exact ih.comp (hv.prodMk (ht.comp measurable_snd))

end ListReader

end
end V8.RealModel
