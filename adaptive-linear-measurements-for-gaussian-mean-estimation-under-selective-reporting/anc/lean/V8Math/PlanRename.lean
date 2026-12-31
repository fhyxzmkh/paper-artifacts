import V8Math.CapRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J K L S : Type} [MeasurableSpace S]

def relabel (e : I ≃ J) (x : I → ℝ) (j : J) := x (e.symm j)

theorem relabel_meas (e : I ≃ J) : Measurable (relabel e) :=
  (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)).measurable

def renamePlan (e : I ≃ J) (u : K ≃ L) (d : LinearPlan J L S) : LinearPlan I K S where
  first s k i := d.first s (u k) (e i)
  next z k i := d.next (z.1,relabel u z.2) (u k) (e i)
  decode z := d.decode (z.1,relabel u z.2.1,relabel u z.2.2)
  mfirst k i := d.mfirst (u k) (e i)
  mnext k i := (d.mnext (u k) (e i)).comp
    (measurable_fst.prodMk ((relabel_meas u).comp measurable_snd))
  mdecode := d.mdecode.comp (measurable_fst.prodMk
    (((relabel_meas u).comp measurable_snd.fst).prodMk ((relabel_meas u).comp measurable_snd.snd)))
  budget := by
    intro s k
    rcases d.budget s (u k) with h|h
    · left;funext i;exact congrFun h (e i)
    · right;intro a;funext i;exact congrFun (h (relabel u a)) (e i)

def renameRows (e : I ≃ J) (u : K ≃ L) (a : L → J → ℝ) (k : K) (i : I) := a (u k) (e i)

variable [Fintype I] [Fintype J]

theorem relabel_read (e : I ≃ J) (a : J → ℝ) (x : I → ℝ) :
    rowRead (fun i => a (e i)) x = rowRead a (relabel e x) := by
  unfold rowRead
  rw [← e.sum_comp (fun j => a j*relabel e x j)]
  simp only [relabel,Equiv.symm_apply_apply]

theorem rename_pilot (e : I ≃ J) (u : K ≃ L) (d : LinearPlan J L S) (s : S) (x : I → ℝ) :
    relabel u (pilotAnswers (renamePlan e u d) (s,x)) = pilotAnswers d (s,relabel e x) := by
  funext j
  simp only [relabel,renamePlan,pilotAnswers,Equiv.apply_symm_apply]
  exact relabel_read e _ _

theorem rename_realized (e : I ≃ J) (u : K ≃ L) (d : LinearPlan J L S) (s : S) (x : I → ℝ) :
    realizedRows (renamePlan e u d) (s,x) =
      renameRows e u (realizedRows d (s,relabel e x)) := by
  funext k i
  change d.first s (u k) (e i) +
    d.next (s,relabel u (pilotAnswers (renamePlan e u d) (s,x))) (u k) (e i) = _
  rw [rename_pilot]
  rfl

theorem rename_second (e : I ≃ J) (u : K ≃ L) (d : LinearPlan J L S) (s : S) (x : I → ℝ) :
    relabel u (secondAnswers (renamePlan e u d) (s,x)) = secondAnswers d (s,relabel e x) := by
  funext j
  change rowRead (fun i => d.next (s,relabel u (pilotAnswers (renamePlan e u d) (s,x)))
    (u (u.symm j)) (e i)) x = _
  rw [rename_pilot,Equiv.apply_symm_apply]
  exact relabel_read e _ _

theorem rename_output (e : I ≃ J) (u : K ≃ L) (d : LinearPlan J L S) (s : S) (x : I → ℝ) :
    planOutput (renamePlan e u d) (s,x) = planOutput d (s,relabel e x) := by
  change clipLocation (d.decode (s,relabel u (pilotAnswers (renamePlan e u d) (s,x)),
    relabel u (secondAnswers (renamePlan e u d) (s,x)))) = _
  rw [rename_pilot,rename_second]
  rfl

theorem relabel_law (e : I ≃ J) (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (relabel e) (Measure.pi (fun _ : I => P)) (Measure.pi fun _ : J => P) :=
  measurePreserving_arrowCongr' (fun _ => P) (fun _ => P) e (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id P)

end
end V8.RealModel
